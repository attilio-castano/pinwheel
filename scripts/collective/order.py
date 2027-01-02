"""A single pair of unexpanded bit streams yields a two-bit order code."""
from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_wire_cases import require
from .equality import compare_bus
from .programs import HALT, binary, bits
from .resident import check_loads
from .synthesis import Body, Pulse
from .wires import Network, finish

FAST = Body(0, 6, 2, 2, 1)
CLOSE = Pulse(2, 1, 1, 4)
CODES = ("01", "10", "00")  # less, equal, greater


def pulse_mask(symbol):
    """Both sources connect output 1 to X and output 2 to Y."""
    return (symbol ^ 3) << 1


def programs(body=FAST, close=CLOSE):
    launch = Instruction("drive_wait", pins=Pins(enabled=7), guard=Guard(1, 0))
    data = Cell(low_cycles=1, high_cycles=1, low_enabled=body.low, high_enabled=body.high,
                transmit=True, tx_output=0, tx_enable_mode=True)
    tail = Cell(low_cycles=close.width, high_cycles=close.height,
                low_enabled=pulse_mask(close.low), high_enabled=pulse_mask(close.high))
    emitter = lower([launch, Instruction("stream", data), Instruction("pulse", tail), HALT],
                    idle_enabled=7)
    latch = lower([Instruction("stream", Cell(low_cycles=1, high_cycles=body.flag), Guard(3, 1)),
                   HALT], idle_enabled=1)
    read = Cell(receive=True, low_cycles=body.read, high_cycles=body.between)
    start = Instruction("drive_wait", pins=Pins(enabled=1), guard=Guard(3, 2))
    reader = lower([start, Instruction("stream", read), HALT])
    return emitter, emitter, latch, reader


def prediction(left, right, *, flag=2):
    """Reference by first occurrences, independent of the graph search."""
    pairs = [int(a) + 2 * int(b) for a, b in zip(left, right, strict=True)]
    raw = [0]*4 + [3]
    for symbol in pairs:
        raw.extend((symbol, 0, 3))
    raw.extend([2, 2, 1, 1, 1, 1, 2] + [0]*9)
    c = raw.index(1)
    actual = [pair if j < c + flag + 4 else pair & 2 for j, pair in enumerate(raw)]
    d = actual.index(2)
    answer = binary(actual[d+i] & 1 for i in (4, 8))
    return actual, c, d, answer


def compare(network, loaded, left, right, flag, wrong):
    require(0 < len(left) == len(right) <= 64, "Need equal, nonempty preloaded inputs")
    start = min(network.edges)
    before = len(network.changes)
    stop = len(network.completions)
    senders = [loaded[0].submit(bits(left)), loaded[1].submit(bits(right))]
    for p in senders:
        p.pump()
        require(p.tx_accepted == len(left), "Operand not accepted")
    latch = loaded[2].submit(bit_count=1)
    reader = loaded[3].submit(bit_count=2)
    network.settle(20000)
    network.step()
    changes = [(t - start, v[0], v[2]) for t, v in network.changes[before:]]
    launch = next(t for t, go, _ in changes if not go)
    flags = [(t - launch, pair) for t, _, pair in changes if t >= launch]
    done = {i: t - start - launch for t, i in network.completions[stop:]}
    require(all(finish(p) == () for p in [*senders, latch]), "Unexpected helper RX")
    answer = binary(finish(reader))
    expected = CODES[1 + (left > right) - (left < right)]
    predicted, c, d, code = prediction(left, right, flag=flag)
    actual = [pair for (t, pair), (u, _) in zip(flags, flags[1:] + [(len(predicted), 0)])
              for _ in range(t, u)]
    require(predicted == actual and code == answer, f"Mismatch with raw waveform {flags} {answer}")
    final = 5 + 3 * len(left)
    require(done == {0: final+6, 1: final+6, 2: c+flag+3, 3: d+12},
            f"Unexpected completion {done}, c={c}, d={d}")
    require((expected != answer) == wrong, f"Expected {expected}, got {answer} for {left}, {right}")
    return dict(a=left, b=right, rx=answer, expected=expected, wrong=wrong, flags=flags,
                notice=c, request=d, done=done, launch=launch, ticks=min(network.edges)-start)


def run(runner, label, cases, *, flag=2, wrong=False):
    with runner(label, 4) as (chips, hosts, report):
        images = programs(Body(0, 6, flag, 2, 1))
        loaded = [host.load(image) for host, image in zip(hosts, images, strict=True)]
        network = Network(chips, compare_bus)
        with network.connect(hosts):
            rows = [compare(network, loaded, x, y, flag, wrong) for x, y in cases]
        check_loads(images, hosts, rows)
        report.update(cases=rows, programs=[im.words for im in images], flag=flag)
    return report


def trichotomy(runner):
    cases = [("0", "0"), ("0", "1"), ("1", "0"), ("1", "1"),
             ("01", "10"), ("10", "01"),
             ("10000000", "01111111"), ("01111111", "10000000"),
             ("00000001", "00000000"), ("11111110", "11111111"), ("10100101", "10100101"),
             ("1"*32 + "0", "1"*33), ("10"*32, "10"*32), ("10"*32, "01"*32)]
    return run(runner, "trichotomy", cases)


def clamp_controls(runner):
    return [run(runner, "early", [("01", "10")], flag=1, wrong=True),
            run(runner, "late", [("1", "0")], flag=4, wrong=True),
            run(runner, "later-ok", [("01", "10"), ("1", "0")], flag=3)]
