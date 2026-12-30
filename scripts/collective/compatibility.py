"""A common veto on unmet needs. Three Pinwheel endpoints per party.

0 = needs, 1 = neutral, 2 = supplies. D is shared across the whole
group. Each private Y is local to one party. A low wire denotes a sink.
"""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_wire_cases import require

from .programs import HALT, binary

BODY = 338


@dataclass(frozen=True)
class Roles:
    items: tuple[str, ...]

    def __post_init__(self):
        require(len(self.items) >= 2 and 1 <= self.width <= 65535 and
                all(len(s) == self.width and set(s) <= set("012") for s in self.items),
                "Need at least two parties with 1..65535 trits each")

    @property
    def width(self):
        return len(self.items[0])

    def columns(self):
        return zip(*self.items, strict=True)

    def answer(self):
        return all("2" in col or "0" not in col for col in self.columns())


@dataclass(frozen=True)
class Profile(Roles):
    def __post_init__(self):
        super().__post_init__()
        require(self.width <= 62, "Two extra RX positions needed")

    def transcript(self):
        """Logical OR observations through the veto. Later offers may be obscured."""
        active = False
        result = []
        for col in self.columns():
            low = active or "2" in col
            result.append(low)
            active = active or ("0" in col and not low)
        return binary(result+[active])

    def tx(self):
        return [binary(x == symbol for x in s)+"00" for s in self.items for symbol in "20"]


@dataclass(frozen=True)
class Timing:
    period: int = 4
    window: bool = False
    marker: bool = True
    duration: int | None = None

    def __post_init__(self):
        require(self.period in (4, 6, 8) and (self.window or self.period == 4), "Cell timing")
        require(4 <= self.hold <= 514, "Veto pulse too short or long")

    @property
    def hold(self):
        return self.period*64 if self.duration is None else self.duration

    @property
    def center(self):
        return (self.period-2)//2 if self.window else 0

    @property
    def sample(self):
        """Offset after body start, including the RX displacement of one position."""
        return self.period+max(1, self.center)-3

    def images(self, r):
        # In the windowed variant pin 1 on each source suppresses
        # its local Y before or after the chosen need test.
        p, c = self.period, self.center
        lo = max(1, c)
        supplier = Cell(low_cycles=lo, high_cycles=p-lo-1, low_enabled=2 if c else 1,
                        transmit=True, receive=True, tx_invert=True, tx_enable_mode=True)
        demand = Cell(low_cycles=c+1, high_cycles=p-c-2, low_enabled=1,
                      high_enabled=2 if c else 0, transmit=True, tx_enable_mode=True)
        wait = Instruction("drive_wait", pins=Pins(), guard=Guard(2, 0))
        watch = Instruction("stream", Cell(last_low_enabled=int(self.marker)), Guard(3, 3))
        l = min(256, self.hold-3)
        pulse = Instruction("pulse", Cell(low_cycles=l, high_cycles=self.hold-2-l,
                                          low_enabled=1, high_enabled=1))
        veto = lower([wait, watch, pulse, HALT])
        return (lower([Instruction("stream", supplier), HALT]),
                lower([Instruction("stream", demand), HALT]))*r + (veto,)*r

    def deadline(self, n):
        return BODY+(n+2)*self.period+2*(self.hold+5)+12


@dataclass
class Wave:
    drives: list[bytearray]
    raw: list[bytearray]
    hits: list[int]
    stopped: list[int]
    reads: list[str]


def ticks(profile, times=Timing(), phases=None):
    """Build raw pin history, without evaluating the coverage predicate."""
    r, n = len(profile.items), profile.width
    p, c = times.period, times.center
    when = phases if phases is not None else (0,)*r
    require(len(when) == r and all(type(d) is int and 0 <= d <= p for d in when), "Bad phase")
    length = times.deadline(n)
    drives = [bytearray(length) for _ in range(3*r)]
    raw = [bytearray(length) for _ in range(3*r)]
    stopped = [None]*(3*r)
    hits = [-1]*r
    for i, (word, d) in enumerate(zip(profile.items, when, strict=True)):
        a, b = drives[2*i:2*i+2]
        mask = 2 if c else 1
        start = BODY+d
        end = start+p*(n+2)-1
        a[92+d:end+1] = bytes([mask])*(end+1-(92+d))
        b[92+d:end+1] = bytes([1])*(end+1-(92+d))
        for j, trit in enumerate(word+"11"):
            for k in range(p-1):
                t = start+p*j+k
                a[t] = int(trit == "2") | (2 if k < c else 0)
                b[t] = int(trit != "0") | (2 if c and k > c else 0)
        stopped[2*i] = stopped[2*i+1] = end
        if times.marker:
            drives[2*r+i][96+d:98+d] = bytes([1, 1])

    for t in range(length):
        high = not any((drives[2*i][t] | drives[2*r+i][t]) & 1 for i in range(r))
        for i, d in enumerate(when):
            y = not (drives[2*i+1][t] or (drives[2*i][t] & 2))
            raw[2*i][t] = 2 | int(high)
            raw[2*i+1][t] = 3
            raw[2*r+i][t] = int(high) | (int(y) << 1)
            if hits[i] >= 0 or t < 96+d or not (high and y):
                continue
            hits[i] = t
            end = t+4+times.hold
            low = t+5-int(times.marker)
            require(end < length, "Pulse exceeds deadline")
            drives[2*r+i][low:end+1] = bytes([1])*(end-low+1)
            stopped[2*r+i] = end
    require(all(t >= 0 for t in hits), "Detector still waiting")
    reads = []
    for i, d in enumerate(when):
        t = BODY+d+times.sample-p
        reads.append(binary(raw[2*i][t+p*j] & 1 for j in range(n+2)))
    return Wave(drives, raw, hits, stopped, reads)


def check(profile, times=Timing(), phases=None):
    r, n = len(profile.items), profile.width
    when = tuple(phases) if phases is not None else (0,)*r
    require(max(when)-min(when) <= times.center, "Outside skew envelope")
    w = ticks(profile, times, when)
    for rd in w.reads:
        require(rd[-1] == str(int(profile.answer())), "Wrong final RX")
    if times.window:
        return w
    origin = BODY+when[0]
    before = []
    for j, col in enumerate(profile.columns()):
        if "2" not in col and "0" in col:
            before = [i for i, trit in enumerate(col) if trit == "0"]
            first = origin+times.period*j
            break
    idle = origin+times.period*(n+2)
    later = max(idle, first+times.hold+5) if before else idle
    require(w.hits == [first if i in before else later for i in range(r)], "Veto or drain time")
    stream = "0"+profile.transcript().translate(str.maketrans("01", "10"))
    require(w.reads == [stream]*r, "Early response mismatch")
    for j, out in enumerate(stream[1:]):
        t = origin+4*j
        require(w.raw[0][t:t+4] == bytes([2+int(out)]*3+[2]), "Unexpected partial slot")
    return w
