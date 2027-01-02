"""Fixed clocks and independent raw samples for the one-guard date language.

The scheduler knows the latest date of each source. It never evaluates
an input. References to earlier Flow detectors are bound at level zero.
"""
from collections.abc import Mapping
from dataclasses import dataclass, replace

from streaming_wire_cases import require

from .checks import natural
from .flow_date_emit import segments
from .flow_dates import Date, Gap, Layout, arrange, upper
from .slots import ACCEPT, FRAME


@dataclass(frozen=True)
class Timing:
    period: int = 12
    slack: int = 5
    hop: int = 1
    last: int | None = None

    def __post_init__(self):
        require(all(map(natural, (self.period, self.slack, self.hop, self.tail))) and
                4 <= self.period and self.width <= 259 and 2*self.slack < self.period,
                "Unsupported continuous date timing")

    def layout(self, result, *, reuse=True):
        require(type(reuse) is bool, "Unknown placement")
        return arrange(result, admit=(lambda x: segments(self, x) is not None) if reuse else None)

    @property
    def tail(self):
        return self.hop if self.last is None else self.last

    @property
    def width(self):
        return self.period+self.slack

    @property
    def step(self):
        return self.slack+5


@dataclass(frozen=True)
class Schedule:
    layout: Layout
    target: int
    clock: Timing = Timing()
    # First level-zero pulse of date zero, in ticks after the cold upload.
    base: int | None = None
    preload: bool = False

    def __post_init__(self):
        self.layout.check()
        require(all(segments(self.clock, u.offsets) is not None for u in self.units),
                "Clock cannot represent this placement")
        require(type(self.preload) is bool, "Bad preload option")
        b = (FRAME if self.preload else ACCEPT)+self.clock.period+3
        if self.base is None:
            object.__setattr__(self, "base", b)
        require(natural(self.base) and self.base >= b, "Insufficient time for a counted source")
        require(natural(self.target) and self.target <= upper(self.units[-1].term), "Invalid probe")
        self.bounds()

    def quiet(self):
        """End all START frames before any stream runs."""
        return replace(self, base=max(FRAME+self.clock.period+3, self.base), preload=True)

    @property
    def units(self):
        return self.layout.units

    def origin(self, i):
        return self.base+self.units[i].level*self.clock.step

    def send_after(self, key):
        i, pad = key
        return self.clock.step*self.units[i].offsets[pad]

    def duration(self, i):
        return self.clock.step*self.units[i].offsets[-1]+self.clock.width

    def bounds(self):
        # FlowDateWire. Intersect the label bound with the longest path bound.
        # Date zero starts afresh. A gate of cap r needs dates strictly below r.
        c = self.clock
        profile = []
        for u in self.units:
            span = max((profile[j]+c.hop for j, _ in u.inputs), default=0)
            error = min(span, upper(u.term)*c.hop)
            require(error <= c.slack, "No timing guarantee for this level and date range")
            profile.append(error)
        require(profile[-1]+c.tail+c.slack < c.period, "Last wire may mask a different date")
        return tuple(profile)

    def launch(self, i):
        """First frame tick. The raw opening of a one-credit gate is two ticks after ACCEPT."""
        return self.origin(i)-ACCEPT-(7 if isinstance(self.units[i].term, Gap)
                                      else self.clock.period+3)

    @property
    def sample(self):
        """Probe at the final tick of the requested date. A low means equality."""
        return self.origin(-1)+self.clock.period*(self.target+1)-1

    @property
    def release(self):
        c = self.clock
        pulses = (self.origin(i)+c.period*upper(u.term)+z+self.duration(i)
                  for i, (u, z) in enumerate(zip(self.units, self.bounds(), strict=True)))
        return max(self.sample+5, max(pulses))

    @property
    def edges(self):
        return tuple((i, j) for i, u in enumerate(self.units) for j in range(u.outputs))

    def certified(self, shifts):
        c = self.clock
        return all(t <= (c.tail if i == len(self.units)-1 else c.hop)
                   for (i, _), t in shifts.items())

    def shifts(self, delays):
        # Refuse duplicate keys and bool/float aliases such as (False, 0).
        pairs = delays.items() if isinstance(delays, Mapping) else delays
        try:
            pairs = tuple((key, value) for key, value in pairs)
        except (TypeError, ValueError) as exc:
            raise RuntimeError("Expected (chip, pad) to delay pairs") from exc
        shifts = dict.fromkeys(self.edges, 0)
        seen = set()
        for key, value in pairs:
            require(type(key) is tuple and len(key) == 2 and all(map(natural, key)) and
                    key in shifts and key not in seen and natural(value), "Unknown edge or invalid delay")
            shifts[key] = value
            seen.add(key)
        return shifts


@dataclass(frozen=True)
class Trace:
    start: tuple[int, ...]
    result: int

    def check(self, s, data, delays=()):
        """Exact offset at every gate from the last occupied preceding date."""
        values = s.layout.evaluate(data)
        lag = s.shifts(delays)
        require(s.certified(lag), "Outside certified timing")
        z = []
        for i, (u, k, cap, t) in enumerate(zip(s.units, values, s.bounds(), self.start,
                                              strict=True)):
            last = max((z[j]+lag[j, pad] for j, pad in u.inputs if values[j]+1 == k), default=0)
            require(last <= cap and t == s.origin(i)+s.clock.period*k+last,
                    f"Incorrect pulse at producer {i}")
            z.append(last)
        require(self.result == int(values[-1] != s.target), "Wrong final sample")
        return tuple(z)


def replay(s, counts, delays=(), *, external=None):
    """Search every raw guard tick. Do not use the predicted first gap, delay or date.

    counts are actually loaded credits. external contains absolute pulse starts
    for selected detectors. Neither is a vector of gate answers.
    """
    lag = s.shifts(delays)
    length, w = s.release, s.clock.width
    require(len(counts) == len(s.units), "Wrong number of producers")
    starts = []
    for i, (u, count) in enumerate(zip(s.units, counts, strict=True)):
        if external is not None and i in external:
            require(count is None and isinstance(u.term, Date), "Unexpected detector")
            start = external[i]
        elif isinstance(u.term, Gap):
            require(count == 1, "A date gate has one credit")
            low = bytearray(length)
            for key in u.inputs:
                t = starts[key[0]]+s.send_after(key)+lag[key]
                if t < length:
                    low[t:min(t+w, length)] = bytes([1])*min(w, length-t)
            open_at = low.find(0, s.launch(i)+ACCEPT+2)
            require(open_at >= 0, "Gate never opened")
            start = open_at+5
        else:
            require(natural(count) and count > 0, "Missing countdown")
            # A free-running source always matches after LOW. Advance through
            # its HIGH, one boundary, the next LOW and the sampler again.
            low = s.clock.period-3
            poll = s.launch(i)+ACCEPT+low+1
            for _ in range(1, count):
                poll += low+3
            start = poll+5
        require(natural(start) and start+s.duration(i) <= length, "Missed release deadline")
        starts.append(start)
    t = starts[-1]+lag[len(starts)-1, 0]
    return Trace(tuple(starts), int(not t <= s.sample < t+w))
