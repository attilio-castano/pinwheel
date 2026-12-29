"""Raw equality. Use the idle drive of a halted machine as a persistent flag."""

from streaming_wire_cases import require
from .programs import binary, bits, compare_latch, compare_reader, compare_source
from .resident import check_loads
from .wires import Network, finish, open_drain


def compare_bus(time, pads):
    """Three pulled-up nets. A0 + C0 + both 1s to X, B0 + both 2s to Y, D0 to GO."""
    a, b, c, d = pads
    require(c.enabled <= 1 and d.enabled <= 1, "Unexpected output")
    gate = open_drain((a, b), 6)
    x = open_drain((a, c), 1) & (gate >> 1)
    y = open_drain((b,), 1) & (gate >> 2)
    go = open_drain((d,), 1)
    pair = x | (y << 1)
    return go, go, pair, pair


def reference(left, right, low, high, mode="strobed"):
    """Unclamped pairs, then the first (1,0) and the first observed (0,1).

    Pair values are X + 2Y. The two clamped outputs are derived from
    data alone. No RTL waveform is used to place a marker.
    """
    gap = 3 if mode in ("lt", "le") else 0
    raw = [0] * 4 + [gap]
    for a, b in zip(left, right, strict=True):
        pair = int(a) + 2 * int(b)
        raw.extend([0 if mode == "strobed" else pair] * low + [pair] * high + [gap])
    raw.extend([2] * 2 + [2 if mode == "lt" else 3] * 6 + [2] + [1] * 6 + [0])
    notice = raw.index(1)
    observed = [pair if i < notice + 5 else pair & 2 for i, pair in enumerate(raw)]
    request = observed.index(2)
    return observed, notice, request, observed[request + 3] & 1


def compare(network, loaded, left, right, low, high, mode, *, wrong=False):
    start = min(network.edges)
    before = len(network.changes)
    stop = len(network.completions)
    require(0 < len(left) == len(right) <= 64, "Use equal, preloaded TX lengths from 1 to 64")
    senders = [loaded[0].submit(bits(left)), loaded[1].submit(bits(right))]
    for p in senders:
        p.pump()
        require(p.tx_accepted == len(left), "TX was not preloaded")
    latch = loaded[2].submit(bit_count=1)
    require(network.changes[-1][1] == (1, 1, 0, 0), "Bad initial levels")
    require(all(c.snapshot.busy for c in network.chips[:3]), "Premature completion")
    reader = loaded[3].submit(bit_count=1)
    network.settle(20000)
    network.step()
    changes = [(t - start, v[0], v[2]) for t, v in network.changes[before:]]
    launch = next(t for t, go, _ in changes if not go)
    flags = [(t - launch, pair) for t, _, pair in changes if t >= launch]
    request = next(t for t, pair in flags if pair == 2)
    notice = next(t for t, pair in flags if pair == 1)
    done = {i: t - start - launch for t, i in network.completions[stop:]}
    require(all(finish(p) == () for p in [*senders, latch]), "Unexpected intermediate RX")
    answer = binary(finish(reader))
    expected = int({"lt": left < right, "le": left <= right}.get(mode, left == right))
    predicted, first, second, sample = reference(left, right, low, high, mode)
    actual = [pair for (t, pair), (u, _) in zip(flags, flags[1:] + [(len(predicted), 0)])
              for _ in range(t, u)]
    require(predicted == actual and (notice, request, answer) == (first, second, str(sample)),
            f"Mismatch vs count-independent timing model {actual} vs {predicted}")
    require(done == {0: len(predicted) - 2, 1: len(predicted) - 2, 2: first + 4, 3: second + 7},
            "Unexpected completion timing")
    require((answer != str(expected)) == wrong, f"{left} vs {right} returned {answer}, changes {flags}")
    return dict(a=left, b=right, expected=expected, rx=answer, wrong=wrong, launch=launch, flags=flags,
                request=request, notice=notice, done=done, ticks=min(network.edges) - start)


def run(runner, name, cases, *, low=2, high=5, mode="strobed", wrong=False):
    with runner(name, 4) as (chips, hosts, report):
        images = [compare_source(low, high, mode)] * 2 + [compare_latch(), compare_reader()]
        loaded = [h.load(im) for h, im in zip(hosts, images)]
        network = Network(chips, compare_bus)
        with network.connect(hosts):
            rows = [compare(network, loaded, x, y, low, high, mode, wrong=wrong) for x, y in cases]
        check_loads(images, hosts, rows)
        report.update(cases=rows, programs=[im.words for im in images], mode=mode, low=low, high=high)
    return report


def raw_equality(runner):
    return run(runner, "raw", [
        ("0", "0"), ("0", "1"), ("1", "0"), ("1", "1"),
        ("10110100", "10110100"), ("10110101", "10110100"), ("10110100", "10110101"),
        ("10" * 32, "10" * 32), ("10" * 32, "01" * 32),
    ])


def ordering(runner):
    cases = [
        ("01111111", "10000000"), ("10000000", "01111111"), ("01100101", "01100101"),
        ("11111110", "11111111"), ("11111111", "11111110"),
    ]
    return [run(runner, mode, cases, low=1, high=2, mode=mode) for mode in ("eq", "lt", "le")]


def equality_control(runner):
    return run(runner, "crossed", [("01", "11")], low=1, high=1, wrong=True)
