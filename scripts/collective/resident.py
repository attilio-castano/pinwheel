"""Resident protocols. All transfers after the initial loads use ordinary host data."""

from streaming_transport import Opcode
from streaming_wire_cases import require
from .programs import binary, bits, observe_image, offer_image
from .wires import Network, finish, open_drain


def event_bus(time, pads):
    """Ready on output 0. Event on outputs 1 AND 2, tied together with a pull-up."""
    require(pads[-1].enabled == 0, "Observer drove the bus")
    released = open_drain(pads, 7)
    raw = (released & 1) | (2 if released & 6 == 6 else 0)
    return (raw,) * len(pads)


def visit(network, loaded, values, pause):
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
    changes = [(t - start, v[0]) for t, v in network.changes[start_edge:]]
    high = [(t, x >> 1) for t, x in changes if t >= launch and x & 1]
    require(binary(bit for _, bit in high) == ref, f"Invalid slots {changes}")
    events = [(t, x & 1) for t, x in changes if t >= launch and x & 2]
    expected = int("1" in ref)
    require(events and events[0][1] == expected, f"Wrong first event {events}")
    require(all(finish(p) == () for p in pending), "Unexpected emitter RX")
    answer = binary(finish(observer))
    require(answer == str(expected), f"Observer returned {answer} for {values}")
    return dict(inputs=values, expected=ref, rx=answer, pause=pause, changes=changes,
                launch=launch, first_ready=high[0][0], decision=events[0][0], settled=stop - start,
                ticks=min(network.edges) - start)


def run(runner, name, frames, periods, phases, ticks=4):
    count = len(periods)
    with runner(name, count) as (chips, hosts, report):
        images = [offer_image(ticks)] * (count - 1) + [observe_image()]
        loaded = [h.load(im) for h, im in zip(hosts, images)]
        network = Network(chips, event_bus, periods=periods, phases=phases)
        with network.connect(hosts):
            rows = [visit(network, loaded, values, pause) for values, pause in frames]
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
