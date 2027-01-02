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


def labelled(time, pads):
    """Optional mask, a label sender, the counter and a one-bit reader.

    Every sender's 0 goes to ready and every 2 to event. Output 1 of
    the last sender goes to the reader instead of joining event.
    """
    require(pads[-1].enabled == 0 and pads[-2].enabled <= 1, "Unexpected drive")
    mask = open_drain(pads[:-3], 7)
    data = open_drain(pads[-3:-2], 7)
    ready = mask & data & 1
    event = int(mask & 6 == 6 and data & 4 == 4)
    done = open_drain(pads[-2:-1], 1)
    return (ready | (event << 1),) * (len(pads) - 1) + ((data >> 1 & 1) | (done << 1),)


def predict(wire, k, stride, labels=None):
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
    samples = wire if labels is None else labels
    return next(v & 1 for t, v in reversed(samples) if t <= read), read, matches


def select(a, b, k):
    """Reference semantics. Return the kth marked label or zero past the end."""
    indices = [i for i, bit in enumerate(a) if bit == "1"]
    return int(b[indices[k - 1]]) if k <= len(indices) else 0


def visit(network, loaded, a, b, k, stride, *, mismatch, labels):
    start = network.edges[0]
    first = len(network.changes)
    done = len(network.completions)
    payloads = (bits(a), bits(b)) if a is not None else (bits(b),)
    require(a is None or len(a) == len(b), "Unequal slot counts")
    ref = (a if a is not None else "1" * len(b)) if labels else binary(
        x and y for x, y in zip(*payloads, strict=True))
    require(len(ref) <= 64 or len(ref) % 64 == 0, "Refills must be full pairs of beats")
    require(1 <= k <= 65535, "START count out of range")
    emitters = [im.submit(data) for im, data in zip(loaded[:-2], payloads, strict=True)]
    counter = loaded[-2].submit(bit_count=k)
    reader = loaded[-1].submit(bit_count=1)
    require(all(c.snapshot.busy for c in network.chips), "Arming failed")
    launch = network.edges[0]
    for offset in range(0, len(ref), 64):
        if offset:
            # Fixed pause independent of pins and returned data. The senders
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
    data = [(t, raw & 1) for t, _, raw in changes]
    predicted, read, matches = predict(wire, k, stride, data)
    release = next(t for t, _, raw in changes if raw & 2)
    completions = {i: t - start for t, i in network.completions[done:]}
    require(release == read and completions[len(emitters)] == read - 1 and
            completions[len(emitters) + 1] == read + 4,
            f"Completion chain {release}, {completions} does not match predicted read {read}")

    require(all(finish(p) == () for p in (*emitters, counter)), "Unexpected operands on RX")
    answer = binary(finish(reader))
    expected = select(ref, b, k) if labels else int(ref.count("1") >= k)
    require(answer == str(predicted) and (predicted != expected) == mismatch,
            f"Expected {expected} at k={k}, got {answer}, predicted {predicted}")
    return dict(left=a, right=b, k=k, expected=expected, rx=answer, missed=mismatch,
                first_ready=slots[0][0], read=read, last_hit=matches[-1], settled=stop - start,
                ticks=network.edges[0] - start, changes=changes, completions=completions)


def run(runner, name, cases, *, high=4, skip=5, mismatch=False, labels=False):
    mask = cases[0][0] is not None
    require(mask or labels, "Indexing requires labels")
    with runner(name, 4 if mask else 3) as (chips, hosts, report):
        images = [offer_image(1, high)] if mask else []
        images += [offer_image(1, high, label=labels), counter_image(skip), observe_image()]
        loaded = [h.load(im) for h, im in zip(hosts, images)]
        network = Network(chips, labelled if labels else linked)
        with network.connect(hosts):
            rows = [visit(network, loaded, *case, skip + 3, mismatch=mismatch, labels=labels)
                    for case in cases]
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


def selection(runner):
    rows = [
        ("1010", "0010", 2), ("0011", "0010", 2),  # same AND, same weights, different answer
        ("1111", "0101", 1), ("1111", "0101", 2), ("1111", "0101", 3),
        ("1111", "0101", 4), ("1111", "1111", 5), ("0000", "1111", 1),
        ("10" * 64, "01" * 32 + "10" * 32, 33),
    ]
    return run(runner, "selection", rows, labels=True)


def lookup(runner):
    # A column of an arbitrary Boolean table serves as the label input.
    # Same tournament as the timing experiment. START carries the row.
    columns = ("010", "001", "100")
    rows = [(None, col, row + 1) for col in columns for row in range(3)]
    result = run(runner, "lookup", rows, labels=True)
    for i, row in enumerate(result["cases"]):
        col, move = divmod(i, 3)
        require(row["rx"] == str(int((move - col) % 3 == 1)), "Wrong tournament result")
    return result
