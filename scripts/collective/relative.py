"""Five-clock window counts from neighboring BUSY differences.

X high means simultaneous availability. Each guard releases the slot
after a hit. All listeners receive the same number of credits. During
the drain each successor follows the last pulse of its predecessor
before completing its extra matches, independently of absolute skew.
"""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .counting import width
from .programs import HALT
from .runs import common, statistics

FIRST = 339
START = 128


def sender(narrow=False):
    data = Cell(low_cycles=2 if narrow else 1, high_cycles=2 if narrow else 3,
                transmit=True, tx_enable_mode=True,
                low_enabled=3)
    return lower([Instruction("stream", data), HALT])


def listener():
    data = Cell(low_cycles=2, high_enabled=1)
    return lower([Instruction("stream", data, Guard(3, 3)), HALT])


def tail(k):
    return FIRST+5*k+4


def baseline(k):
    """The first guard makes k+1 drain hits when all input slots miss."""
    return tail(k)+5*k+4


def deadline(k, depth):
    return baseline(k)+1+5*(depth-1)


def decode(k, stops):
    """The reference for each stage is its neighbor's actual completion."""
    require(1 <= len(stops) <= k < MAX_BITS, "Bad measurement size")
    total, offset = divmod(baseline(k)+1-stops[0], 5)
    require(offset <= 1 and 0 <= total <= k, "Invalid first measurement")
    result = [total]
    last = k
    for i, (a, b) in enumerate(zip(stops[:-1], stops[1:], strict=True), 1):
        runs, residue = divmod(b-a-4, 5)
        total -= runs
        require(residue <= 1 and 0 <= runs <= last and 0 <= total <= k-i, "Invalid gap")
        last = runs
        result.append(total)
    return tuple(result)


def static(paths):
    return lambda i, j, t: paths[i][j]


@dataclass
class Wave:
    data: list
    drives: list
    hits: list
    stops: tuple


def trace(rows, depth, delay, *, margin=0, narrow=False):
    """delay(i,j,t) selects a raw tap at t or t-1, separately for
    each receiver i and owner j. Index -1 denotes the preceding guard.
    A larger margin is for controls beyond the guaranteed envelope.
    """
    k = width(rows)
    require(1 <= depth <= k < MAX_BITS, "Bad chain dimensions")
    size = deadline(k, depth)+margin+1
    sends = []
    for row in rows:
        high = 2 if narrow else 3
        raw = bytearray([1])*92+bytearray(FIRST+int(narrow)-92)
        for x in row:
            raw.extend([int(x)]*high+[0]*(5-high))
        raw.extend([0]*(high+1))
        raw.extend([1]*(size-len(raw)))
        sends.append(raw)

    def tap(i, j, t):
        d = delay(i, j, t)
        require(type(d) is int and 0 <= d <= 1+margin, "Illegal path")
        return t-d

    data, drives, events, stops = [], [], [], []
    for i in range(depth):
        observed = bytearray(size)
        for t in range(size):
            x = all(s[r] for j, s in enumerate(sends) if (r := tap(i, j, t)) >= 0)
            r = tap(i, -1, t) if i else -1
            y = r < 0 or not drives[-1][r]
            observed[t] = int(x)+2*int(y)
        sink = bytearray(size)
        t = START+93
        sink[t+2:] = bytes([1])*(size-t-2)
        hits = []
        for j in range(k+1):
            hit = observed.find(3, t)
            require(0 <= hit and hit+4 < size, "Missing completion by the deadline")
            hits.append(hit)
            span = 3 if j < k else size-hit-4
            sink[hit+4:hit+4+span] = bytes(span)
            t = hit+5
        data.append(observed)
        drives.append(sink)
        events.append(hits)
        stops.append(hits[-1]+4)
    return Wave(data, drives, events, tuple(stops))


def verify(rows, wave):
    """Check each successful window and the final transition between stages."""
    x, k = common(rows), width(rows)
    counts = statistics(x, len(wave.stops))
    require(decode(k, wave.stops) == counts, "Relative decoder error")
    suffix = x
    for i, (hits, count) in enumerate(zip(wave.hits, counts, strict=True)):
        wanted = [FIRST+5*j for j, b in enumerate(suffix) if b == "1"]
        require(len(wanted) == count and all(t <= a <= t+1 for a, t in
                zip(hits[:count], wanted, strict=True)), "Wrong data event")
        extra = hits[count:]
        start = 0
        if not i:
            require(extra[0]-tail(k) in (0, 1), "Wrong first high")
        else:
            prior = wave.hits[i-1][counts[i-1]:]
            require(len(prior) <= len(extra) and all(a-b in (4, 5) for a, b in
                    zip(extra[:len(prior)], prior, strict=True)), "Skipped a drain pulse")
            start = len(prior)-1
        require(all(b-a == 5 for a, b in zip(extra[start:], extra[start+1:])), "Extra stall")
        suffix = "".join(min(a, b) for a, b in zip(x, "0"+suffix[:-1], strict=True))
    return counts
