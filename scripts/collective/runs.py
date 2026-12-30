"""A chain of equal four-clock guards measures contiguous shared availability.

The input to each sender is one ordinary bitmap. No erosion, enumeration
of starting points or feedback-dependent host traffic at any sender.
"""
from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .counting import width
from .programs import HALT, binary

SLOT = 339


def sender():
    data = Cell(low_cycles=1, high_cycles=2, transmit=True, tx_enable_mode=True, low_enabled=3)
    return lower([Instruction("stream", data), HALT])


def stage():
    return lower([Instruction("stream", Cell(high_enabled=1), Guard(3, 3)), HALT])


def common(rows):
    width(rows)
    return binary("0" not in col for col in zip(*rows, strict=True))


def statistics(x, depth):
    """Reference by maximal runs, independent of clocks and the chain."""
    counts = [0]*len(x)
    for word in x.split("0"):
        if word:
            counts[len(word)-1] += 1
    available, total = 0, 0
    answers = []
    for n in reversed(counts):
        available += n
        total += available
        answers.append(total)
    return tuple(reversed(answers[-depth:]))


def differences(tallies):
    """First differences count runs of at least i. Second differences
    count runs of exactly i. Only return values determined by the data.
    """
    require(len(tallies) > 1, "Need at least two lengths")
    result = tuple(a-b for a, b in zip(tallies[:-1], tallies[1:], strict=True))
    require(min(result) >= 0, "Nonmonotone counts")
    return result


def origin(k):
    return tail(k)+4*(k+1)


def tail(k):
    return SLOT+4*k+3


def decode(stops, k):
    require(1 <= len(stops) <= k < MAX_BITS, "Invalid meter or slot count")
    answers = []
    for d, t in enumerate(stops):
        n, extra = divmod(origin(k)-t, 4)
        require(extra == 0 and 0 <= n <= k-d, "Impossible finishing time")
        answers.append(n)
    return tuple(answers)


def credits(k, depth):
    require(1 <= depth <= k < MAX_BITS, "Need one trailing zero and a positive count")
    return tuple(k+1-d for d in range(depth))


def trace(x, depth, *, late=0, start=128, pad=True, subtract=0):
    """Resolve every guard at the first eligible raw tick. Delays affect
    just the interstage links. Return sink levels before each clock.
    """
    k = len(x)
    close = origin(k)+16+depth*late
    raw = bytearray([1])*92+bytearray(SLOT-92)
    for ch in x:
        raw.extend([int(ch), int(ch), 0, 0])
    if pad:
        raw.extend([0]*3)
    else:
        raw.pop()
    raw.extend([1]*(close-len(raw)))
    previous = bytearray(close)
    done, drives = [], []
    for budget in credits(k, depth):
        sink = bytearray(close)
        target = budget-subtract
        require(target > 0, "Missing match")
        t = start+92
        sink[t+2:] = bytes([1])*(close-t-2)
        for j in range(target):
            while t < close and (not raw[t] or (t >= late and previous[t-late])):
                t += 1
            require(t+4 < close, "Drain timeout")
            t += 4
            span = 2 if j+1 < target else close-t
            sink[t:t+span] = bytes(span)
        drives.append(sink)
        previous = sink
        done.append(t)
    return raw, drives, tuple(done)
