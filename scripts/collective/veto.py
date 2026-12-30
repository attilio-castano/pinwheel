"""Use the lifetime of an output pulse as a synchronous bit of memory.

Every data strobe sees the previous hit through an active-low pin.
Every clearing strobe comes after the vetoes have expired. The number
of earlier hits is therefore in the completion time of each guard.
"""
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from . import remoteness
from .alignment_pins import FIRST, STEP, tx_drive
from .programs import bits

PULSE = FIRST+4
STRIDE = 7
OUT = 4
WIDTH = 5


def clock(n):
    require(type(n) is int and n > 0 and 3*n+2 <= MAX_BITS, "Guard window")
    return "1"*n+"01"*(n+1)


def fall(n, hits):
    require(0 <= hits <= n, "Hit count")
    return PULSE+8*(n+1)+16*(n-hits)+4


def count(n, when):
    hits, extra = divmod(fall(n, 0)-when, 16)
    require(not extra and 0 <= hits <= n, "Invalid completion time")
    return hits


def combine(m, n, owners):
    """Private enables within a vertex. They must all be released in clearing."""
    cols = [[True]*m for _ in range(n)]
    for who, word in owners:
        require(type(who) is int and 0 <= who < m and len(bits(word)) == n, "Private wire")
        for row, good in zip(cols, bits(word), strict=True):
            row[who] &= good
    return tuple(tuple(row) for row in cols)


def eligibility(initial):
    return tuple(PULSE-(1 if hot else 6) for hot in initial)


def validate(graph, owners, clocked, initial, lag, wire_lag):
    m = remoteness.size(graph)
    n = len(clocked)
    require(len(initial) == m and all(type(x) is bool for x in initial), "Initial bits")
    require(type(lag) is int and 0 <= lag <= 5 and type(wire_lag) is int and 0 <= wire_lag <= 7,
            "Unsupported delay")
    require(len(clock(n)) == 3*n+2 and tuple(clocked) == combine(m, n, owners), "Private activity")


def predict(graph, owners, clocked, initial, lag, wire_lag, length):
    """Build enables by looking only at scheduled clock edges and physical vetoes.

    Releases precede the first low phase. The final fetch pulls the
    output low for a single clock. No prior graph solution is used.
    """
    validate(graph, owners, clocked, initial, lag, wire_lag)
    n, m = len(clocked), len(graph)
    ticks = clock(n)
    drives = [tx_drive(FIRST, ticks, length)]
    permits = [tx_drive(FIRST, w+"1"*(2*n+2), length) for _, w in owners]
    ready = list(eligibility(initial))
    veto = [bytearray(length) for _ in graph]
    events = [[] for _ in graph]
    for line, t in zip(veto, ready, strict=True):
        line[t-3:t+2] = bytes([7])*WIDTH

    for t, enable in enumerate(drives[0]):
        if t < min(ready) or enable:
            continue
        if all(len(seq) == n+1 for seq in events):
            break
        blocked = {v for (v, _), wave in zip(owners, permits, strict=True) if wave[t-wire_lag] & 1}
        for v in range(m):
            if len(events[v]) > n or ready[v] > t or v in blocked:
                continue
            if any(veto[w][t-lag] for w in graph[v]):
                continue
            events[v].append(t)
            ready[v] = t+STRIDE
            width = 1 if len(events[v]) == n+1 else WIDTH
            veto[v][t+OUT:t+OUT+width] = bytes([7])*width

    require(all(len(e) == n+1 and e[-1] <= fall(n, 0)-4 for e in events), "Failed to clear")
    actual = tuple(count(n, e[-1]+4) for e in events)
    for hits, seq in zip(actual, events, strict=True):
        require(seq[hits:] == [PULSE+8*(n+1)+16*j for j in range(n+1-hits)], "Bad clear train")
    return drives+permits+veto, events, actual
