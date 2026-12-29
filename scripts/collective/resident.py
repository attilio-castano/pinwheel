"""Resident protocols. All transfers after the initial loads use ordinary host data."""

from streaming_transport import Opcode
from streaming_wire_cases import require
from .programs import binary, bits, observe_image, offer_image, subset_code
from .timing import observe, regular
from .wires import Network, finish, open_drain


def offer_pins(pads):
    """Ready on output 0. Event on outputs 1 AND 2, tied together with a pull-up."""
    released = open_drain(pads, 7)
    return (released & 1) | (2 if released & 6 == 6 else 0)


def event_bus(time, pads):
    require(pads[-1].enabled == 0, "Observer drove the bus")
    return (offer_pins(pads[:-1]),) * len(pads)


def check_loads(images, hosts, rows):
    for image, host in zip(images, hosts, strict=True):
        counts = host.transport.opcode_counts
        require(counts[Opcode.WRITE] == len(image.words) and counts[Opcode.COMMIT] == 1 and
                counts[Opcode.START] == counts[Opcode.RELEASE] == len(rows), "Program was reloaded")


def visit(network, loaded, values, pause, k, expect_miss=False):
    start = min(network.edges)
    start_edge = len(network.changes)
    start_done = len(network.completions)
    observer_phase = network.edges[-1] - start
    streams = tuple(map(bits, values))
    ref = binary(all(slot) for slot in zip(*streams, strict=True))
    require(len(streams) + 1 == len(loaded) and len(ref) <= 64, "Invalid round")
    # First put all senders in the boundary phase with empty FIFOs. Only
    # then arm the observer, so that the preceding idle cannot count.
    pending = [image.submit(payload) for image, payload in zip(loaded, streams)]
    observer = loaded[-1].submit(bit_count=1)
    require(all(c.snapshot.busy for c in network.chips), "Failed to arm")
    for p in pending[:-1]:
        p.pump()
    observer.host.transport.idle(pause)
    require(all(c.snapshot.busy for c in network.chips) and
            network.changes[-1][1][0] == 0, "False detection before last offer")
    launch = min(network.edges) - start
    # Serial order is independent of all operands and wire levels. No host
    # reads or decisions are needed during this evaluation.
    pending[-1].pump()
    stop = network.settle(50000)
    # settle stops on the last post-edge completion. Observe its effect
    # through the same pre-edge interface as every other transition.
    network.step()
    changes = [(t - start, v[0]) for t, v in network.changes[start_edge:]]
    high = [(t, x >> 1) for t, x in changes if t >= launch and x & 1]
    require(binary(bit for _, bit in high) == ref, f"Invalid slots {changes}")
    events = [(t, x & 1) for t, x in changes if t >= launch and x & 2]
    hits = [t for t, bit in high if bit]
    expected = int(len(hits) >= k)
    require(events and [t for t, bit in events if bit] == hits and
            events[-1][1] == 0, f"Wrong event sequence {events}")
    decision = hits[k - 1] if expected else next(t for t, bit in events if not bit)
    prediction = observe(changes, launch, network.periods[-1], observer_phase, k)
    completed = [t - start for t, i in network.completions[start_done:] if i == len(loaded) - 1]
    require(completed == [prediction.done], f"Unexpected completion {completed} vs {prediction}")
    require(all(finish(p) == () for p in pending), "Unexpected emitter RX")
    answer = binary(finish(observer))
    require(answer == str(prediction.answer), f"Sample prediction differs from RX {answer}")
    if expect_miss:
        require(expected and answer == "0", "Lost the missed hit")
    else:
        require(answer == str(expected), f"Observer returned {answer} for {values}")
    return dict(inputs=values, expected=ref, rx=answer, pause=pause, changes=changes,
                launch=launch, first_ready=high[0][0], decision=decision, settled=stop - start,
                ticks=min(network.edges) - start, sample=prediction.raw_time, seen=prediction.seen,
                observer_done=completed[0], observer_phase=observer_phase, missed=expect_miss)


def run(runner, name, frames, periods, phases, *, low=4, high=4, k=1, expect_miss=False):
    count = len(periods)
    with runner(name, count) as (chips, hosts, report):
        images = [offer_image(low, high)] * (count - 1) + [observe_image(k)]
        loaded = [h.load(im) for h, im in zip(hosts, images)]
        network = Network(chips, event_bus, periods=periods, phases=phases)
        with network.connect(hosts):
            rows = [visit(network, loaded, values, pause, k, expect_miss) for values, pause in frames]
        check_loads(images, hosts, rows)
        report.update(cases=rows, programs=[im.words for im in images], periods=periods, phases=phases,
                      k=k, low=low, high=high)
    return report


def resident(runner):
    return run(runner, "resident", [
        (("00010000", "10111100"), 37),
        (("00010000", "10101100"), 117),
        (("11111111", "00000001"), 0),
        (("1", "1"), 249),
    ], (4, 5, 7), (0, 1, 2))


def agreement(runner):
    triples = [(0, 0, 0), (0, 0, 1), (255, 255, 255), (9, 8, 9), (0, 255, 253), (112, 112, 112)]
    frames = [(tuple(map(subset_code, values)), pause) for pause, values in
              zip((0, 12, 34, 56, 78, 91), triples, strict=True)]
    report = run(runner, "agreement", frames, (4, 5, 7, 4), (0, 1, 2, 3), k=4)
    for row, values in zip(report["cases"], triples, strict=True):
        require(row["rx"] == str(int(len(set(values)) == 1)), "Wrong equality result")
        row.update(values=values)
    return report


def threshold_cases(runner):
    frames = [(("0" * 32, "1" * 32), 0),
              (("1" * 32, "1" * 32), 137),
              (("1" * 32, "1" * 31 + "0"), 71),
              (("01" * 32, "11" * 32), 4)]
    return run(runner, "count", frames, (1, 1, 1), (0, 0, 0), k=32)


def sampling(runner):
    """Every sender succeeds. Can the observer use all the hits it samples?"""
    results = []
    for name, low, high, period, miss in (("missed", 4, 4, 3, True), ("spaced", 7, 4, 3, False),
                                         ("fast", 1, 1, 1, False)):
        frames = [(("1111", "1111"), 0), ((subset_code(0),) * 2, 1)]
        report = run(runner, name, frames, (1, 1, period), (0, 0, 0), low=low, high=high, k=4,
                     expect_miss=miss)
        for row in report["cases"]:
            offset = row["first_ready"]
            changes = [(t - offset, x) for t, x in row["changes"] if t >= offset]
            prediction = regular(bits(row["expected"]), high + 3, low + 1)
            require(changes == prediction, f"Unpredicted slot boundaries {changes} vs {prediction}")
        results.append(report)
    return results
