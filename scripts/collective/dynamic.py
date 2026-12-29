"""A START count becomes an operand. Use completion of one chip to clock another."""

from streaming_wire_cases import require
from .programs import binary, bits, counter_image, observe_image, offer_image
from .resident import check_loads, offer_pins
from .wires import Network, finish, open_drain


def linked(time, pads):
    """Both senders and the counter see ready/event. The reader sees ready/done."""
    require(pads[3].enabled == 0 and pads[2].enabled <= 1, "Unexpected drive")
    pair = offer_pins(pads[:2])
    done = open_drain(pads[2:3], 1)
    return pair, pair, pair, (pair & 1) | (done << 1)


def predict(wire, k, stride):
    """Use only pre-edge bus values. Time advances to the next eligible event."""
    idx, cursor = 0, wire[0][0]
    matches = []
    for _ in range(k):
        while idx + 1 < len(wire) and wire[idx + 1][0] <= cursor:
            idx += 1
        while not wire[idx][1] & 2:
            idx += 1
            cursor = wire[idx][0]
        matches.append(cursor)
        cursor += stride
    read = matches[-1] + 5
    return next(v & 1 for t, v in reversed(wire) if t <= read), read, matches


def visit(network, loaded, a, b, k, stride, *, mismatch):
    start = network.edges[0]
    first = len(network.changes)
    done = len(network.completions)
    payloads = bits(a), bits(b)
    ref = binary(x and y for x, y in zip(*payloads, strict=True))
    require(len(ref) <= 64 or len(ref) % 64 == 0, "Refills must be full pairs of beats")
    require(1 <= k <= 65535, "START count out of range")
    emitters = [im.submit(data) for im, data in zip(loaded[:2], payloads)]
    counter = loaded[2].submit(bit_count=k)
    reader = loaded[3].submit(bit_count=1)
    require(all(c.snapshot.busy for c in network.chips), "Arming failed")
    launch = network.edges[0]
    for offset in range(0, len(ref), 64):
        if offset:
            # Fixed pause independent of pins and returned data. Both senders
            # consume their two beats and hold the bus low during the gap.
            reader.host.transport.idle(1024)
        for sender in emitters:
            sender.pump(scheduled_bits=64 if offset else None)
    stop = network.settle(2000 + k * stride)
    network.step()

    changes = [(t - start, raw[0], raw[-1]) for t, raw in network.changes[first:] if t >= launch]
    wire = []
    for t, v, _ in changes:
        if not wire or wire[-1][1] != v:
            wire.append((t, v))
    require(wire and wire[-1][1] == 2, "No terminal event")
    slots = [(t, v >> 1) for t, v in wire if v & 1]
    require(binary(x for _, x in slots) == ref, "Sender stream changed")
    predicted, read, matches = predict(wire, k, stride)
    release = next(t for t, _, raw in changes if raw & 2)
    completions = {i: t - start for t, i in network.completions[done:]}
    require(release == read and completions[2] == read - 1 and completions[3] == read + 4,
            f"Completion chain {release}, {completions} does not match predicted read {read}")

    require(all(finish(p) == () for p in (*emitters, counter)), "Unexpected operands on RX")
    answer = binary(finish(reader))
    expected = int(ref.count("1") >= k)
    require(answer == str(predicted) and (predicted != expected) == mismatch,
            f"Expected {expected} at k={k}, got {answer}, predicted {predicted}")
    return dict(left=a, right=b, k=k, expected=expected, rx=answer, missed=mismatch,
                first_ready=slots[0][0], read=read, last_hit=matches[-1], settled=stop - start,
                ticks=network.edges[0] - start, changes=changes, completions=completions)


def run(runner, name, cases, *, high=4, skip=5, mismatch=False):
    with runner(name, 4) as (chips, hosts, report):
        images = [offer_image(1, high)] * 2 + [counter_image(skip), observe_image()]
        loaded = [h.load(im) for h, im in zip(hosts, images)]
        network = Network(chips, linked)
        with network.connect(hosts):
            rows = [visit(network, loaded, *case, skip + 3, mismatch=mismatch) for case in cases]
        check_loads(images, hosts, rows)
        report.update(cases=rows, programs=[im.words for im in images], high=high, skip=skip)
    return report


def dynamic(runner):
    return run(runner, "dynamic", [
        ("11011010", "01101101", 2),
        ("11011010", "01101101", 3),
        ("1", "1", 1),
        ("1" * 64, "1" * 64, 64),
        ("1" * 64, "1" * 64, 65),
        ("10" * 64, "1" * 128, 33),
    ])


def dynamic_controls(runner):
    return [
        run(runner, "short", [("1", "1", 1)], high=2, mismatch=True),
        run(runner, "double", [("10", "11", 2)], skip=1, mismatch=True),
    ]
