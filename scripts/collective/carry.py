"""A full adder with carry represented by a guard's next eligible test.

Numbers enter and leave least significant bit first. For each input bit, A
and B independently send seven symbols. G launches the operation and then
carries the sum pulses emitted by C. D samples one bit every 35 clocks.
"""

from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_transport import MAX_BITS
from streaming_wire_cases import require
from .programs import HALT, bits
from .two_line import play, repeat, schedule


def programs(shift=0):
    a = lower([Instruction("drive_wait", pins=Pins(enabled=1), guard=Guard(1, 0)),
               Instruction("stream", Cell(low_cycles=2, high_cycles=2,
               transmit=True, tx_enable_mode=True)), HALT], idle_enabled=1)
    c = lower([Instruction("drive_wait", pins=Pins(), guard=Guard(2, 0)),
               Instruction("stream", Cell(low_cycles=2, high_cycles=3,
               high_enabled=1), Guard(1, 1)), HALT])
    d = lower([Instruction("pulse", Cell(low_cycles=1, high_cycles=1,
               low_enabled=1, high_enabled=1)),
               Instruction("stream", Cell(low_cycles=30+shift,
               high_cycles=4-shift, receive=True)), HALT])
    return a, a, c, d


CODES = (("0111100", "0110010"), ("0111100", "0001110"))


def encode(a, b, n):
    return tuple("".join(code[(value >> i) & 1] for i in range(n))
                 for code, value in zip(CODES, (a, b), strict=True))


def predict(a, b, n, shift=0):
    """Predict both wire histories without consulting the simulator or the sum."""
    left, right = encode(a, b, n)
    stop = 4 + 35*n
    x = [0, 0, 0, 0, 1]
    for l, r in zip(bits(left), bits(right), strict=True):
        x.extend([int(l and r)]*4 + [1])
    hits = []
    eligible = 5
    for tick in range(eligible, len(x)):
        if x[tick] and tick >= eligible:
            hits.append(tick)
            eligible = tick + 7
    require(len(hits) == 4*n, "Hit budget")
    end = hits[-1]+6
    size = max(stop, end)+2
    x.extend([0]*(size-len(x)))
    g = [0]*size
    g[4:7] = [1]*3
    for t in hits[:-1]:
        g[t+6:t+9] = [1]*3
    g[end:] = [1]*(size-end)
    sample = [32 + shift + 35*i for i in range(n)]
    return list(zip(g, x, strict=True)), hits, sample, (stop, stop, end, stop)


def scripts(ports, tag, left, right, n):
    """Separate host scripts fixed before connecting, independent of the carry."""
    return schedule(ports, tag, left, right, n, 4*n, 5, 35*n+12)


def visit(net, ports, tag, a, b, width, shift):
    n = width+1
    require(0 < width and 7*n <= MAX_BITS and 0 <= min(a, b) and max(a, b) < 2**width,
            "Unsigned operands and one extra carry column must fit")
    left, right = encode(a, b, n)
    plans = scripts(ports, tag, left, right, n)
    row = play(net, plans, tag, 7*n, predict(a, b, n, shift))
    value = int(row["rx"][::-1], 2)
    require((value == a+b) == (shift == 0), f"Unpredicted {a} + {b} = {value}")
    return dict(row, a=a, b=b, width=width, value=value)


def run(runner, label, cases, shift=0):
    return repeat(runner, "add-" + label, programs(shift), cases, visit, shift=shift)


def adder(runner):
    # The 108+90 transfer visits every possible (a,b,carry) exactly once
    # in its eight data columns. The ninth column returns any overflow.
    return run(runner, "resident", [(108, 90, 8), (0, 0, 1), (255, 1, 8), (255, 255, 8),
                                    (511, 1, 9), (2**32-1, 1, 32)])


def adder_controls(runner):
    return [run(runner, f"shift{s}", [(108, 90, 8)], s) for s in (-1, 1)]


def adder_cold(runner):
    """Separate cold starts to compare with the typed package witnesses."""
    return [run(runner, f"cold-{x}", [(x, y, 8)]) for x, y in ((108, 90), (255, 1))]


def adder_long(runner):
    return run(runner, "long", [(int("f1c33000"*32, 16), int("1910ffbb"*32, 16), 1024)])


def adder_limit(runner):
    """Fill all but one TX bit. End with a carry across 4,681 positions."""
    width = MAX_BITS//7 - 1
    blocks, tail = 585, width - 585*8
    a = int("6c"*blocks, 16) + ((2**tail-1) << (8*blocks))
    b = int("5a"*blocks, 16) + (1 << (8*blocks))
    report = run(runner, "limit", [(a, b, width)])
    require(report["cases"][0]["value"] == 2**width + int("c6"*blocks, 16), "Carry chain")
    return report
