"""One six-clock family for every two-input, one-output Boolean function.

The table index is 2*A+B. Operands are raw, unexpanded streams. A bit
selects the arrival of a pulse, B selects the observation time. The
reader returns one bit per pair through its ordinary RX stream.
"""
from dataclasses import dataclass
from itertools import product

from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_wire_cases import require
from .programs import HALT, binary, bits
from .resident import check_loads
from .wires import Network, finish, open_drain


def resolve(time, pads):
    """X = A0 & A2 & B1, Y = B0 & A1, G = C0 & D0. A2 is used by the table protocol."""
    a, b, c, d = pads
    g = open_drain((c, d), 1)
    x = int((open_drain((a,), 5) | open_drain((b,), 2)) == 7)
    y = open_drain((b,), 1) & (open_drain((a,), 2) >> 1)
    return g, g, x | (g << 1), g | (y << 1)


@dataclass(frozen=True)
class Logic:
    low: int
    high: int
    sink_low: int
    sink_high: int
    swap: bool
    invert_x: bool
    invert_y: bool

    def inputs(self, a, b):
        x, y = (b, a) if self.swap else (a, b)
        return x ^ self.invert_x, y ^ self.invert_y

    def value(self, a, b):
        x, y = self.inputs(a, b)
        event = 0 if x else 1
        sample = 4 if y else 6
        distance = sample - event
        inside = self.high + 3 <= distance <= self.high + 3 + self.low
        return not (self.sink_low if inside else self.sink_high)

    def table(self):
        return sum(int(self.value(i >> 1, i & 1)) << i for i in range(4))


def synthesize():
    """Enumerate the three timing choices that can rearm within five clocks."""
    choices = {}
    for swap, ix, iy in product((False, True), repeat=3):
        for lo, hi in ((1, 1), (1, 2), (2, 1)):
            for low, high in ((1, 0), (0, 1), (0, 0), (1, 1)):
                shape = Logic(lo, hi, low, high, swap, ix, iy)
                choices.setdefault(shape.table(), shape)
    return choices


def programs(shape):
    begin = Instruction("drive_wait", pins=Pins(enabled=3), guard=Guard(1, 0))
    # When swapping roles, move the TX data and the other signal's mask
    # together. No pad connection or private host operand changes.
    output = int(shape.swap)
    auxiliary = 1 << (1-output)
    a = lower([begin, Instruction("stream", Cell(low_cycles=2, high_cycles=3,
               low_enabled=auxiliary, tx_output=output, tx_invert=shape.invert_x,
               tx_enable_mode=True, transmit=True)),
               Instruction("pulse", Cell(low_cycles=1, high_cycles=3, low_enabled=3)),
               HALT], idle_enabled=3)
    b = lower([begin, Instruction("pulse", Cell(low_cycles=1, high_cycles=2,
               low_enabled=3, high_enabled=3)),
               Instruction("stream", Cell(low_cycles=1, high_cycles=4,
               high_enabled=auxiliary, tx_output=output, tx_invert=shape.invert_y,
               tx_enable_mode=True, transmit=True)), HALT], idle_enabled=3)
    c = lower([Instruction("drive_wait", pins=Pins(), guard=Guard(2, 0)),
               Instruction("stream", Cell(low_cycles=shape.low, high_cycles=shape.high,
               low_enabled=shape.sink_low, high_enabled=shape.sink_high), Guard(1, 1)), HALT])
    d = lower([Instruction("drive_wait", pins=Pins(enabled=1), guard=Guard(2, 2)),
               Instruction("stream", Cell(low_cycles=1, high_cycles=1, receive=True),
                           Guard(2, 2)), HALT])
    return (b, a, c, d) if shape.swap else (a, b, c, d)


def prediction(shape, left, right, *, terminal=True):
    """Raw levels and halt edges from the two input words, with no simulated chip state."""
    n = len(left)
    require(0 < n == len(right) <= 64, "Need equal, nonempty preloaded words")
    last = 9 + 6*n
    size = last + 8
    x = [0] * size
    y = [0] * size
    y[9] = 1
    events, samples = [], []
    for j, (a, b) in enumerate(zip(bits(left), bits(right), strict=True)):
        p, q = shape.inputs(a, b)
        start = 9 + 6*j
        x[start:start+2] = [int(p), 1]
        y[start+4:start+7] = [int(q), int(q), 1]
        events.append(start if p else start+1)
        samples.append(start+4 if q else start+6)
    x[last] = 1
    if terminal:
        events.append(last)
    finished = events[-1] + shape.high + 3
    g = [1 - shape.sink_high] * (finished + 1) + [1] * (size - finished - 1)
    for j, t in enumerate(events):
        length = 1 if j == len(events)-1 else 1 + shape.low
        k = t + shape.high + 3
        g[k:k+length] = [1 - shape.sink_low] * length
    g[:13] = [0] * 13  # launch driver, released after the first Y marker
    done = [last + 1, last]
    if shape.swap:
        done.reverse()
    done += [finished, samples[-1] + 4]
    return list(zip(g, x, y, strict=True)), events, samples, done


def apply(table, left, right):
    return binary((table >> (2 * int(a) + int(b))) & 1 for a, b in zip(left, right, strict=True))


def visit(network, loaded, left, right, table, shape, *, terminal=True):
    expected, events, samples, ends = prediction(shape, left, right, terminal=terminal)
    start = min(network.edges)
    before = len(network.changes)
    stop = len(network.completions)
    senders = [loaded[0].submit(bits(left)), loaded[1].submit(bits(right))]
    for p in senders:
        p.pump()
        require(p.tx_accepted == len(left), "Operand not accepted")
    helper = loaded[2].submit(bit_count=len(left)+int(terminal))
    reader = loaded[3].submit(bit_count=len(left))
    network.settle(3000)
    network.step()
    changes = [(t-start, v[0], v[2] & 1, v[3] >> 1) for t, v in network.changes[before:]]
    launch = next(t for t, g, _, _ in changes if not g)
    flags = [(t-launch, (g, x, y)) for t, g, x, y in changes if t >= launch]
    done = {i: t-start-launch for t, i in network.completions[stop:]}
    require(all(finish(p) == () for p in [*senders, helper]), "Unexpected helper RX")
    answer = binary(finish(reader))
    seen = [levels for (t, levels), (u, _) in zip(flags, flags[1:] + [(len(expected), None)])
            for _ in range(t, u)]
    require(seen == expected, f"Wire mismatch {table:x}, {left}, {right}, {flags}, {expected}")
    require(done == dict(enumerate(ends)), f"Halt mismatch for {table:x}, {done} vs {ends}")
    require(answer == binary(seen[t][0] for t in samples), "Capture time mismatch")
    target = apply(table, left, right)
    require((answer == target) == terminal, f"Logic {table:x} returned {answer} for {left}, {right}")
    return dict(a=left, b=right, rx=answer, expected=target, flags=flags, events=events, samples=samples,
                terminal=terminal, launch=launch, done=done, ticks=min(network.edges)-start)


def run(runner, label, table, cases, *, terminal=True):
    shape = synthesize()[table]
    with runner(label, 4) as (chips, hosts, report):
        images = programs(shape)
        loaded = [host.load(image) for host, image in zip(hosts, images, strict=True)]
        network = Network(chips, resolve)
        with network.connect(hosts):
            rows = [visit(network, loaded, x, y, table, shape, terminal=terminal) for x, y in cases]
        check_loads(images, hosts, rows)
        report.update(cases=rows, programs=[im.words for im in images], table=table)
    return report


def logic(runner):
    # Every ordered transition between two-bit symbols, including same-symbol runs.
    pairs = "00102031121322330"
    word = (binary(int(p) >> 1 for p in pairs), binary(int(p) & 1 for p in pairs))
    return [run(runner, f"logic-{table:x}", table, [word]) for table in range(16)]


def streaming_xor(runner):
    cases = [("0", "0"), ("1", "1"), ("01001101", "00110101"),
             ("01"*32, "10"*32), ("0"*32+"1"*32, "1"*63+"0")]
    return [run(runner, "bit-xor", 6, cases),
            run(runner, "bit-no-terminal", 6, [("0", "0")], terminal=False)]
