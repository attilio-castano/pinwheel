"""Public-pin regressions for shared-line reductions and elapsed-time computations."""

from itertools import product

from streaming_wire_cases import require
from .programs import (alice, binary, bits, bob, complementary, composition, intersection_image,
                       marker_image, threshold, timed_image)
from .wires import Network, finish, open_drain

MASKS = ("11011010", "01101101", "10111100")
PERIODS = (4, 5, 7)
PHASES = (0, 1, 2)


def bus_rises(network):
    """First sampling event of each observed low-to-high transition."""
    rises, prev = [], 1
    for t, raw in network.changes:
        if raw[0] & 1 and not prev:
            rises.append((t, raw[0] >> 1))
        prev = raw[0] & 1
    return rises


def intersection_case(runner, name, values, *, periods=PERIODS, ticks=(4, 4, 4), pause=137, split=False,
                      expect_miss=False):
    inputs = tuple(map(bits, values))
    reference = binary(all(slot) for slot in zip(*inputs, strict=True))
    with runner(name, 3) as (chips, hosts, report):
        images = [intersection_image(t) for t in ticks]
        loaded = [h.load(image) for h, image in zip(hosts, images)]
        network = Network(chips, periods=periods, phases=PHASES)
        with network.connect(hosts):
            pending = [load.submit(payload) for load, payload in zip(loaded, inputs)]
            link = hosts[0].transport
            for part in range(2 if split else 1):
                for j in (1, 0):
                    pending[j].pump(max_bits=32 if split else 64)
                link.idle(pause)
                require(len(bus_rises(network)) == 32 * part, "Clock advanced without all three offers")
                pending[2].pump(max_bits=32 if split else 64)
            if expect_miss:
                link.idle(1300)
                require([c.snapshot.busy for c in chips] == [0, 0, 1], "Expected divergent completion")
                count = len(bus_rises(network))
                link.idle(700)
                require(len(bus_rises(network)) == count and chips[2].snapshot.busy, "Unexpected recovery")
            else:
                network.settle(50000)
            rises = bus_rises(network)
            wire = binary(bit for _, bit in rises)
            rx = [binary(finish(p)) if not c.snapshot.busy else None for c, p in zip(chips, pending)]
        if expect_miss:
            require(reference == "00001000" and wire == "01001000" and rx == [wire, wire, None],
                    "Lost the known wrong-answer trace")
        else:
            require(wire == reference and rx == [reference] * 3, "Wires or host results differ from AND")
        report.update(inputs=values, expected=reference, rx=rx, rises=rises, periods=periods,
                      phases=PHASES, ticks=ticks, pause=pause, split=split, counterexample=expect_miss,
                      programs=[im.words for im in images])
    return report


def intersection(runner):
    return intersection_case(runner, "intersection", MASKS)


def bus_controls(runner):
    values = (12, 18, 30)
    divisors = tuple(binary(v % q == 0 for q in range(1, 31)) for v in values)
    common = intersection_case(runner, "divisors", divisors, pause=51)
    require([i for i, b in enumerate(common["rx"][0], 1) if b == "1"] == [1, 2, 3, 6], "Divisor check")
    return [
        common,
        intersection_case(runner, "empty", (*MASKS[:2], "10110100"), pause=0),
        intersection_case(runner, "refill", tuple(s * 8 for s in MASKS), pause=223, split=True),
        intersection_case(runner, "miss", MASKS, periods=(2, 3, 19), expect_miss=True),
        intersection_case(runner, "adjusted", MASKS, periods=(2, 3, 19), ticks=(38, 25, 4)),
    ]


def marker(host, chip, width):
    """Offline third chip. Its output trace depends only on the desired deadline."""
    image = marker_image(width)
    loaded = host.load(image)
    start = chip.cycle
    require(finish(loaded.submit(bit_count=1)) == (), "Unexpected marker sample")
    samples = [r["observation"] for r in chip.records if r["cycle"] > start]
    require(len(samples) == chip.cycle - start, "Truncated reference")
    high = []
    for s in samples:
        require(s["enabled"] in (0, 2) and s["levels"] == 0, "Invalid reference drive")
        high.append(int(s["enabled"] == 0))
    wave = high[high.index(0):]
    require(wave.index(1) == width and all(wave[width:]), "Marker width changed")
    return image.words, wave


def measure(chips, hosts, left, right, ref, expected, last_rise):
    images = [timed_image(d) for d in (left, right)]
    loaded = [h.load(im) for h, im in zip(hosts, images)]
    pending = [load.submit(bit_count=1) for load in loaded]
    require(all(c.snapshot.busy and c.snapshot.enabled == 1 for c in chips), "Did not arm")

    def resolve(t, pads):
        require(all(p.enabled <= 1 for p in pads), "Participant drove timing reference")
        return (open_drain(pads, 1) | ref[t] << 1,) * 2

    network = Network(chips, resolve)
    stop = network.settle(len(ref))
    rx = [binary(finish(p)) for p in pending]
    require(rx == [str(int(expected))] * 2, f"Wrong decision {rx} at {stop}")
    rises = bus_rises(network)
    require(len(rises) == len(left) == len(right) and rises[-1][0] == last_rise, "Wrong barrier timing")
    return dict(left=left, right=right, rx=rx, rises=rises, done=stop,
                programs=[im.words for im in images])


def timed_cases(runner, name, cases):
    with runner(name, 3) as (chips, hosts, report):
        markers, rows = {}, []
        for a, b, width, expected, rise in cases:
            if width not in markers:
                markers[width] = marker(hosts[2], chips[2], width)
            row = measure(chips[:2], hosts[:2], a, b, markers[width][1], expected, rise)
            rows.append(dict(row, marker_width=width))
        report.update(cases=rows, references={str(w): pair[0] for w, pair in markers.items()})
    return report


def xor(runner):
    return timed_cases(runner, "xor", [
        (complementary(x), complementary(y), threshold(2, 2), x != y, 44 if x != y else 36)
        for x, y in product("01", repeat=2)])


def timed_controls(runner):
    def cases():
        for width in (42, 43, 50, 51):
            for b in "01":
                yield (complementary("0"), complementary(b), width,
                       width <= (42 if b == "0" else 50), 36 if b == "0" else 44)
        a = "0110"
        for b in ("0110", "0111", "0101", "0001", "1001"):
            distance = sum(x != y for x, y in zip(a, b))
            yield (complementary(a), complementary(b), threshold(8, 6), distance >= 2, 144 + 8 * distance)
    return timed_cases(runner, "window", cases())


def tournament(runner):
    # Rock, paper, scissors. Bob encodes the column, independently of Alice's choice.
    columns = [(False, True, False), (False, False, True), (True, False, False)]
    return timed_cases(runner, "tournament", [
        (alice(i, 3), bob(columns[j]), threshold(3, 3), (i - j) % 3 == 1, 66 if (i - j) % 3 == 1 else 58)
        for i, j in product(range(3), repeat=2)])


def byte_cases(runner):
    def cases():
        for x, y in [(0, 0), (255, 255), (0, 1), (1, 0), (0, 36), (17, 255)]:
            a, b = composition(x), composition(y)
            d = sum(abs(i - j) for i, j in zip(a, b))
            yield a, b, threshold(5, 8), x != y, 126 + 4 * d
    return timed_cases(runner, "byte", cases())
