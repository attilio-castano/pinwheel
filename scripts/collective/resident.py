"""Resident protocols. All transfers after the initial loads use ordinary host data."""

from streaming_transport import Opcode
from streaming_wire_cases import require
from .programs import binary, bits, observe_image, offer_image, subset_code
from .wires import Network, finish, open_drain


def event_bus(time, pads):
    """Ready on output 0. Event on outputs 1 AND 2, tied together with a pull-up."""
    require(pads[-1].enabled == 0, "Observer drove the bus")
    released = open_drain(pads, 7)
    raw = (released & 1) | (2 if released & 6 == 6 else 0)
    return (raw,) * len(pads)


def visit(network, loaded, values, pause, k):
    start = min(network.edges)
    start_edge = len(network.changes)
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
    require(all(finish(p) == () for p in pending), "Unexpected emitter RX")
    answer = binary(finish(observer))
    require(answer == str(expected), f"Observer returned {answer} for {values}")
    return dict(inputs=values, expected=ref, rx=answer, pause=pause, changes=changes,
                launch=launch, first_ready=high[0][0], decision=decision, settled=stop - start,
                ticks=min(network.edges) - start)


def run(runner, name, frames, periods, phases, ticks=4, k=1):
    count = len(periods)
    with runner(name, count) as (chips, hosts, report):
        images = [offer_image(ticks)] * (count - 1) + [observe_image(k)]
        loaded = [h.load(im) for h, im in zip(hosts, images)]
        network = Network(chips, event_bus, periods=periods, phases=phases)
        with network.connect(hosts):
            rows = [visit(network, loaded, values, pause, k) for values, pause in frames]
        for image, host in zip(images, hosts):
            counts = host.transport.opcode_counts
            require(counts[Opcode.WRITE] == len(image.words) and counts[Opcode.COMMIT] == 1 and
                    counts[Opcode.START] == counts[Opcode.RELEASE] == len(rows), "Program was reloaded")
        report.update(cases=rows, programs=[im.words for im in images], periods=periods, phases=phases)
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
