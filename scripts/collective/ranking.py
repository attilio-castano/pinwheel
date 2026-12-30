"""A bitmap query followed by simultaneous ranked replies.

Positive bits are releases on the query and key inputs and low drives
on the payload bus. A sink is a 1 in an output enable mask. The three
counter pins are pause on X, data D, and strobe S, in that order.
"""
from dataclasses import dataclass
from functools import reduce
from operator import or_

from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .programs import HALT, bits


@dataclass(frozen=True)
class Contest:
    query: str
    keys: tuple[str, ...]
    payloads: tuple[str, ...]
    take: int
    distance: bool = False
    costs: tuple[int, ...] = ()
    max_cost: int = 0

    def __post_init__(self):
        r, n, b = len(self.keys), len(self.query), self.width
        require(type(self.take) is int and 1 <= self.take <= r == len(self.payloads) and b > 0,
                "Panel size")
        require(type(self.distance) is bool and type(self.max_cost) is int and self.max_cost >= 0,
                "Invalid metric")
        require(len(self.penalties) == r and all(type(p) is int and 0 <= p <= self.max_cost
                for p in self.penalties), "Invalid penalty")
        require(self.scale*n+self.max_cost+2 <= MAX_BITS, "Sentinel count overflows")
        require(b <= 62 and self.take*b <= 64, "Payload or RX space exceeded")
        bits(self.query)
        for k, v in zip(self.keys, self.payloads, strict=True):
            require(len(bits(k)) == n and len(bits(v)) == b, "Inconsistent lengths")

    @property
    def width(self):
        return len(self.payloads[0]) if self.payloads else 0

    @property
    def penalties(self):
        return self.costs or (0,)*len(self.keys)

    @property
    def scale(self):
        return 2 if self.distance else 1

    @property
    def counts(self):
        n = len(self.query)
        weights = (k.count("1") if self.distance else 0 for k in self.keys)
        return tuple(n+1+p+w for p, w in zip(self.penalties, weights, strict=True)) + (
            self.scale*n+self.max_cost+2,)


@dataclass(frozen=True)
class Timing:
    period: int = 4
    # Automatic choice puts the final fetch under the pause at p=4.
    early: bool | None = None
    hold: bool = True
    delay: int = 0  # extra raw clocks on the feedback path alone
    data_delay: int = 0  # extra raw clocks on D relative to S

    def __post_init__(self):
        require(type(self.period) is int and 4 <= self.period <= 8 and
                all(type(n) is int and n >= 0 for n in (self.delay, self.data_delay)) and
                (self.early is None or type(self.early) is bool) and type(self.hold) is bool,
                "Timing range")

    @property
    def mark(self):
        return self.period == 4 if self.early is None else self.early

    def pause(self, width):
        return 5+4*width+self.delay-self.period


def images(c, timing=Timing()):
    p = timing.period

    # The requester's second pin marks the tail, including padding.
    def source(mask):
        return lower([Instruction("stream", Cell(low_cycles=1, high_cycles=c.scale*p-2,
                     low_enabled=mask | 1, high_enabled=mask, transmit=True, tx_enable_mode=True)),
                     HALT])

    def participant(v):
        collect = Instruction("stream", Cell(low_cycles=p-3, high_cycles=1,
                              last_low_enabled=int(timing.mark)), Guard(3, 3))

        def announce(bit):
            drive = int(timing.hold) | (int(bit) << 1)
            return Instruction("pulse", Cell(low_enabled=drive, high_enabled=drive | 4))

        return lower([collect, *map(announce, v), HALT])

    dummy = lower([Instruction("stream", Cell(low_cycles=p-3), Guard(3, 3)), HALT],
                  idle_enabled=4)
    ready = Instruction("drive_wait", guard=Guard(2, 2), pins=Pins())
    reader = lower([ready, Instruction("stream", Cell(receive=True), Guard(2, 0)), HALT])
    return (source(2), *(source(0) for _ in c.keys), *map(participant, c.payloads), dummy, reader)


@dataclass(frozen=True)
class Group:
    score: int
    members: tuple[int, ...]
    data: str


def ranking(c):
    """Specification. Each key gets exactly one score and one group."""
    q = int(c.query, 2)
    scores = [(-(q ^ int(k, 2)).bit_count() if c.distance else (q & int(k, 2)).bit_count()) - penalty
              for k, penalty in zip(c.keys, c.penalties, strict=True)]
    groups = []
    for score in sorted(set(scores), reverse=True):
        members = tuple(i for i, s in enumerate(scores) if s == score)
        data = reduce(or_, (int(c.payloads[i], 2) for i in members))
        groups.append(Group(score, members, format(data, f"0{c.width}b")))
    return groups


def expected(c, timing=Timing()):
    """Closed form. All clocks are relative to the first data slot."""
    p, b, n = timing.period, c.width, len(c.query)
    groups = ranking(c)
    offset = n-int(c.query, 2).bit_count() if c.distance else n
    stops = [None]*len(c.keys)
    times, body = [], ""
    for pos, g in enumerate(groups):
        end = p*(c.scale*n+offset-g.score) + timing.pause(b)*pos
        for i in g.members:
            stops[i] = end
        if pos < c.take:
            body += g.data
            times.extend(end+7+4*j for j in range(b))
    pad = p*(2*c.scale*n+1+c.max_cost) + timing.pause(b)*len(groups)
    length = b*c.take
    times.extend(pad+5+4*j for j in range(length-len(body)))
    return stops+[pad], times, body.ljust(length, "0")


def source_mask(word, t, p, extra):
    """Output enables. A stalled or boundary TX pin drives low."""
    i, k = divmod(t, p)
    if i >= len(word):
        return 0
    return extra | int(t < 0 or k == p-1 or word[i] == "0")


@dataclass
class Run:
    counters: list[bytearray]
    hits: list[list[int]]
    samples: list[int]
    data: str
    # Inputs of each counter, including the sentinel, then of the reader.
    wires: list[bytearray]
    length: int


def ticks(c, timing=Timing()):
    """Causal event model. Uses no scores or predicted ranking.

    The next raw test is p clocks after a hit. A pulse has a boundary,
    a low, a high and a fetch clock. The first one begins five raw
    clocks after the winning test. Last-low also drives on entry to
    the final cell, before the winning decision has been made.
    """
    r, p, b = len(c.keys), timing.period, c.width
    counts = c.counts
    limit = p*(c.scale*len(c.query)+counts[-1]) + (r+1)*(4*b+timing.delay+6) + 4*c.take*b+16
    counters = [bytearray(limit) for _ in counts]
    wires = [bytearray(limit) for _ in range(len(counts)+1)]
    hits = [[] for _ in counts]
    next_test = [0]*len(counts)
    samples, data = [], []
    goal = c.take*b
    for t in range(limit):
        who = t-timing.delay
        combined = reduce(or_, (row[t] for row in counters))
        feedback = 0 if who < 0 else reduce(or_, (row[who] for row in counters)) & 1
        query = source_mask(c.query, t, p*c.scale, 2)
        x = int(not ((query & 1) or feedback))
        d = t-timing.data_delay
        bit = int(d >= 0 and any(row[d] & 2 for row in counters))
        request = bool(combined & 4)
        wires[-1][t] = 3 ^ (int(request)*2 + bit)
        if request and len(samples) < goal and (not samples or t >= samples[-1]+4):
            samples.append(t)
            data.append(str(bit))
        for i, budget in enumerate(counts):
            y = int(not (query & 2)) if i == r else 1-source_mask(c.keys[i], t, p*c.scale, 0)
            wires[i][t] = x | (y << 1)
            if t < next_test[i] or len(hits[i]) == budget or not (x and y):
                continue
            hits[i].append(t)
            next_test[i] = t+p
            row = counters[i]
            if i < r and timing.mark and len(hits[i]) == budget-1:
                row[t+5:t+p+2] = bytes([1])*(p-3)
            if len(hits[i]) < budget:
                continue
            if i == r:
                row[t+5:] = bytes([4])*(limit-t-5)
                continue
            if timing.mark:
                row[t+4] = 1
            for j, value in enumerate(c.payloads[i]):
                mask = int(timing.hold) | (int(value) << 1)
                a = t+5+4*j
                row[a:a+4] = bytes((mask, mask, mask | 4, mask))
    require(tuple(map(len, hits)) == counts and len(samples) == goal, "Did not drain")
    return Run(counters, hits, samples, "".join(data), wires, limit)


def check(c, timing=Timing()):
    trial = ticks(c, timing)
    ends, samples, data = expected(c, timing)
    require([h[-1] for h in trial.hits] == ends, "Unexpected ranking times")
    require(trial.samples == samples and trial.data == data, "Reply mismatch")
    return trial
