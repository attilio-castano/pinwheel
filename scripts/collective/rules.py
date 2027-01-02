"""A circuit of timed replies on one pulled-up wire.

Each node tests a conjunction of earlier slots. Its answer can be
positive or negated. It either contributes ones at fixed destinations
or contributes an entire live TX burst. All contributions and the
requester's data are ORed at each slot. Positions are numbered from zero.
"""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_wire_cases import require

from .programs import HALT, binary, bits

FETCH = 91   # pre-edge fetch of the first instruction after START
BODY = 338   # first TX body with immediate post-START bulk transfer
LOW = Guard(1, 0)
SYNC = FETCH+6  # first high in a pulse with four low clocks


def wait(guard):
    return Instruction("drive_wait", pins=Pins(), guard=guard)


def hold(ticks):
    """An exact instruction budget between fetches, without driving D."""
    if ticks == 2:
        return [wait(Guard())]
    cells = []
    while ticks:
        require(ticks >= 4, f"Cannot delay {ticks} clocks")
        n = ticks if ticks <= 514 else min(514, ticks-4)
        lo = min(256, n-3)
        cells.append(Instruction("pulse", Cell(low_cycles=lo, high_cycles=n-lo-2)))
        ticks -= n
    return cells


def transmit(p, master=False, recovery=True):
    return Instruction("stream", Cell(high_cycles=p-2, low_enabled=int(master and recovery),
                       transmit=True, receive=master, tx_invert=True, tx_enable_mode=True))


@dataclass(frozen=True)
class Rule:
    reads: tuple[int, ...]
    writes: tuple[int, ...]
    invert: bool = False
    live: bool = False

    def __post_init__(self):
        require(type(self.invert) is bool and type(self.live) is bool and self.reads and self.writes,
                "A rule needs tests and outputs")
        seq = self.reads+self.writes
        require(all(type(i) is int and i >= 0 for i in seq) and tuple(sorted(set(seq))) == seq,
                "Each rule must read and then write in strictly increasing order")
        require(not self.live or self.writes[-1]+1 == self.writes[0]+len(self.writes),
                "TX destinations must be consecutive")

    def initial_run(self):
        """A single stream can test a whole block. Other tests use drive-wait."""
        if self.live:
            return 0
        return next((i for i, j in enumerate(self.reads) if j-i != self.reads[0]), len(self.reads))

    def active(self, values):
        return all(values[i] for i in self.reads) != self.invert

    def advance(self, period):
        """Align the late path instead, by leading data or one whole TX body."""
        return (period-1 if self.live else 1) if self.invert else 0


@dataclass(frozen=True)
class Circuit:
    width: int
    rules: tuple[Rule, ...]
    period: int = 4
    sync: bool = True

    def __post_init__(self):
        require(type(self.width) is int and 1 <= self.width <= 63, "One extra RX position needed")
        require(type(self.sync) is bool, "Invalid sync")
        require(type(self.period) is int and 4 <= self.period <= 258, "Invalid body size")
        require(all(r.writes[-1] < self.width for r in self.rules), "Position outside frame")

    def slot(self, i):
        return BODY+self.period*(i+1)-2

    @property
    def counts(self):
        return (self.width+1, *(len(r.writes) if r.live else r.initial_run() for r in self.rules))

    @property
    def length(self):
        """Stop with a fixed allowance for late control cases."""
        return self.slot(self.width)+self.period+8

    def compile(self, r):
        p = self.period
        k = r.initial_run()
        # f is the next available pre-edge fetch on the all-on-time path.
        f = FETCH
        code = []
        if self.sync:
            # D starts high even before the first START. Await low then high.
            code.extend([wait(LOW), wait(Guard(1, 1))])
            f = SYNC+3
        if k:
            code += hold(self.slot(r.reads[0])-(p-3)-f)
            code.append(Instruction("stream", Cell(low_cycles=p-3), LOW))
            f = self.slot(r.reads[k-1])+4
        for i in r.reads[k:]:
            code += hold(self.slot(i)+1-f)
            code.append(wait(LOW))
            f = self.slot(i)+3
        if r.live:
            code += hold(self.slot(r.writes[0])-r.advance(p)-2-f)
            code.append(transmit(p))
        else:
            for j in r.writes:
                high = self.slot(j)-r.advance(p)
                delay = high-f-2
                if delay > 256:
                    code += hold(delay-1)
                    delay = 1
                require(delay >= 1, "Insufficient time to emit the first pulse")
                code.append(Instruction("pulse", Cell(low_cycles=delay, high_enabled=1)))
                f = high+1
        require(len(code) < 64, "Program exceeds ROM")
        return lower([*code, HALT])

    def images(self, recovery=True):
        sync = Instruction("pulse", Cell(low_cycles=4, high_cycles=4, low_enabled=1))
        start = [sync] if self.sync else []
        master = lower([*start, transmit(self.period, True, recovery), HALT])
        return (master, *map(self.compile, self.rules))


@dataclass(frozen=True)
class Offer:
    request: str
    rows: tuple[str, ...] = ()

    def tx(self, c):
        """One RX dummy requires one trailing TX dummy. All other wires are local."""
        require(len(bits(self.request)) == c.width, "Wrong request width")
        require(len(self.rows) == sum(r.live for r in c.rules), "Wrong number of bursts")
        result = [self.request+"0"]
        rows = iter(self.rows)
        for r in c.rules:
            row = next(rows) if r.live else ""
            require(not r.live or len(bits(row)) == len(r.writes), "Wrong burst size")
            result.append(row)
        return result


def evaluate(c, offer):
    """Boolean specification, independent of all the timing details."""
    values = list(bits(offer.request))
    rows = offer.tx(c)[1:]
    for r, row in sorted(zip(c.rules, rows, strict=True), key=lambda pair: pair[0].writes[0]):
        if r.active(values):
            for j, bit in zip(r.writes, row or "1"*len(r.writes), strict=True):
                values[j] |= bit == "1"
    return binary(values)


@dataclass
class Wave:
    logical: str
    driven: list[bytearray]
    raw: bytearray
    delays: list[int]
    stopped: list[int]


def ticks(c, offer, *, recovery=True, shift=None):
    """Causal test model. Every TX body, boundary, pulse and test uses raw clock time.

    Discover the displacement by waiting for an actual low at each test.
    No reference answer or Boolean conjunction participates in the loop.
    """
    tx = offer.tx(c)
    n, p = c.length, c.period
    driven = [bytearray(n) for _ in tx]
    raw = bytearray(n)
    end = BODY+p*len(tx[0])-1
    stopped = [end]+[-1]*len(c.rules)
    if recovery:
        driven[0][FETCH+1:end+1] = bytes([1])*(end-FETCH)
    if c.sync:
        driven[0][FETCH+1:SYNC] = bytes([1])*(SYNC-FETCH-1)
        driven[0][SYNC:SYNC+4] = bytes(4)
        driven[0][SYNC+4] = 1
    for j, bit in enumerate(tx[0]):
        first = BODY+p*j
        driven[0][first:first+p-1] = bytes([int(bit)])*(p-1)
    cursor = [0]*len(c.rules)
    delay = list(shift if shift is not None else [0]*len(c.rules))
    require(len(delay) == len(c.rules) and all(type(d) is int for d in delay), "Bad launch offsets")
    if c.sync:
        # First drive-wait tests at raw FETCH-1 relative to local START.
        require(all(FETCH-1+d+2 <= SYNC for d in delay), "A listener may miss the start edge")
        delay = [0]*len(c.rules)
    else:
        require(all(-1 <= d <= 1 for d in delay), "Unsupported unsynchronized offset")
    for t in range(n):
        raw[t] = 2 if any(row[t] for row in driven) else 3
        for k, r in enumerate(c.rules):
            pos = cursor[k]
            if pos == len(r.reads) or t != c.slot(r.reads[pos])+delay[k]:
                continue
            if raw[t] == 3:
                delay[k] += 1
                continue
            cursor[k] += 1
            if cursor[k] != len(r.reads):
                continue
            d = delay[k]-r.advance(p)
            for j, bit in zip(r.writes, tx[k+1] or "1"*len(r.writes), strict=True):
                first = c.slot(j)+d
                length = p-1 if r.live else 1
                require(t < first <= n-length, "Output time outside experiment")
                if bit == "1":
                    driven[k+1][first:first+length] = bytes([1])*length
            stopped[k+1] = c.slot(r.writes[-1])+d+(p-1 if r.live else 1)
    require(all(0 <= t < n for t in stopped), "Rule still waiting at deadline")
    logical = binary(raw[c.slot(j)] == 2 for j in range(c.width))
    return Wave(logical, driven, raw, delay, stopped)


def check(c, offer, *, shift=None):
    """Check every slot and each accumulated one-clock displacement."""
    c.images()
    wave = ticks(c, offer, shift=shift)
    target = evaluate(c, offer)
    require(wave.logical == target, "Wire differs from Boolean circuit")
    for d, r in zip(wave.delays, c.rules, strict=True):
        require(d == int(any(target[j] == "0" for j in r.reads)), "Wrong accumulated delay")
    return wave
