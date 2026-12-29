"""One guard toggles a stored parity over the intersection of two streams.

A and B offer 001 for 0 and 111 for 1. X low is active. Both offer
signals must be 1 to suppress the two leading runs of active ticks.
The last symbol of every column is a 1 with a low boundary. After
the last boundary, X stays low until the next launch.
"""
from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_transport import MAX_BITS
from streaming_wire_cases import require
from .programs import HALT, binary, bits
from .two_line import play, repeat, schedule


def programs(shift=0):
    a = lower([Instruction("drive_wait", pins=Pins(enabled=1), guard=Guard(1, 0)),
               Instruction("stream", Cell(low_cycles=1, high_cycles=2,
               low_enabled=1, transmit=True, tx_enable_mode=True)), HALT], idle_enabled=1)
    c = lower([Instruction("drive_wait", pins=Pins(), guard=Guard(2, 0)),
               Instruction("stream", Cell(low_cycles=3, high_cycles=1,
               high_enabled=1), Guard(1, 0)), HALT])
    d = lower([Instruction("pulse", Cell(low_cycles=9+shift, high_cycles=1,
               low_enabled=1, high_enabled=1)),
               Instruction("stream", Cell(low_cycles=10, high_cycles=1, receive=True)), HALT])
    return a, a, c, d


def encode(values):
    return "".join("111" if b else "001" for b in bits(values))


def reference(left, right):
    total = 0
    expected = []
    for a, b in zip(bits(left), bits(right), strict=True):
        total += int(a and b)
        expected.append(total % 2)
    return binary(expected), total


def predict(left, right, shift=0, extra=1):
    """Use just the encoded raw wire and the guard recurrence."""
    n = len(left)
    signals = (bits(encode(left)), bits(encode(right)))
    x = [0]*5
    for a, b in zip(*signals, strict=True):
        x.extend([int(a and b)]*3 + [0])
    end = len(x)
    hits = []
    s = 6
    while len(hits) < 2*n+extra:
        while s < end and x[s]:
            s += 1
        hits.append(s)
        s += 6
    samples = [20+shift+12*i for i in range(n)]
    stops = (end-1, end-1, hits[-1]+4, samples[-1]+4)
    size = max(stops)+2
    x.extend([0]*(size-end))
    g = [0]*size
    for s in hits[:-1]:
        g[s+4:s+8] = [1]*4
    g[hits[-1]+4:] = [1]*(size-hits[-1]-4)
    g[:12+shift] = [0]*(12+shift)
    return list(zip(g, x, strict=True)), hits, samples, stops


def visit(net, ports, tag, left, right, shift, extra, wrong):
    n = len(left)
    require(0 < n == len(right) and 3*n <= MAX_BITS, "Unsupported lengths")
    plans = schedule(ports, tag, encode(left), encode(right), n, 2*n+extra, 4, 16+15*n)
    row = play(net, plans, tag, 3*n, predict(left, right, shift, extra))
    target, count = reference(left, right)
    require((row["rx"] != target) == wrong, f"Unpredicted parity for {left}, {right}")
    if extra:
        require(row["done"][2] == 10 + 12*n + 3*count + count%2, "Wrong completion count")
    return dict(row, a=left, b=right, target=target, count=count)


def run(runner, label, cases, shift=0, extra=1, wrong=False):
    return repeat(runner, "parity-" + label, programs(shift), cases, visit,
                  shift=shift, extra=extra, wrong=wrong)


def parity(runner):
    return run(runner, "resident", [("0", "1"), ("1", "1"), ("00111101", "10010111"),
                                    ("1"*64, "1"*64), ("0"*64, "1"*64),
                                    ("110010101"*57, "0101101"*73+"10")])


def parity_controls(runner):
    cases = [("00111101", "10010111")]
    return [run(runner, f"offset{d}", cases, shift=d, wrong=d != 1) for d in (-1, 1, 2)] + [
            run(runner, "no-tail", [("0"*8, "1"*8)], extra=0, wrong=True)]
