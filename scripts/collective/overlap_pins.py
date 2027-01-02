"""Two resolved wires plus two return pins. Read the BUSY timestamps only."""
from dataclasses import asdict

from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_transport import Opcode, decode_request
from streaming_wire_cases import require

from . import bank
from .counting import width
from .feedback_pins import START
from .final_pins import match
from .lanes import TAG
from .overlap import Layout, census, predict
from .programs import HALT


def source(layout, role, read):
    """The partner sink suppresses either the late or the early part of TX."""
    low, high = layout.phases[role]
    tx = Cell(low_cycles=low, high_cycles=high, transmit=True, tx_enable_mode=True,
              low_enabled=2 if role else 1, high_enabled=0 if role else 2)
    words = [Instruction("stream", tx)]
    if read:
        words.append(Instruction("drive_wait", pins=Pins(enabled=2 if role else 4),
                                 guard=Guard(1, 0)))
        words.append(Instruction("drive_wait", pins=Pins(enabled=4 if role else 2),
                                 guard=Guard(2, 0)))
    return lower([*words, HALT])


def observer(layout, code):
    cell = Cell(high_cycles=layout.stride-3, high_enabled=1)
    return lower([Instruction("stream", cell, Guard(3, code)), HALT], idle_enabled=2)


def board(layout, left, right, lags, reader, cables):
    rows = (*left, *right)
    slots = width(rows)
    size, first = len(rows), 0 if reader == "A" else len(left)
    a = [bank.Tap(i, j) for i in range(len(left)) for j in range(2)]
    b = [bank.Tap(i, j) for i in range(len(left), size) for j in range(2)]
    (b if reader == "A" else a).append(bank.Tap(first, 2))
    wires = [((), ())]*size + [(a, b)]*2
    wires[first] = ((bank.Tap(size, 1, cables[0]),), (bank.Tap(size+1, 1, cables[1]),))
    images = [source(layout, i >= len(left), i == first) for i in range(size)]
    images.extend(observer(layout, role) for role in (1, 2))
    programs = bank.plans(images)
    bank.launch(programs, (slots,)*size+layout.credits(slots), 0)
    for plan, row, skew in zip(programs[:size], rows, lags, strict=True):
        bank.supply(plan, TAG, 0, row, layout.period, skew=skew)
    release = START + slots*layout.period + layout.deadline(slots)+1
    for plan in programs:
        bank.close(plan, TAG, release)
    return images, wires, programs, first, release


def observer_pins(stride, times, length):
    # The waiting and high phases sink pin 0. A boundary and low last
    # two clocks in total. Only the terminal state sinks pin 1.
    pins = bytearray([1])*length
    for t in times:
        pins[t+stride:t+stride+2] = b"\0\0"
    rest = times[-1]+stride+1
    pins[rest:] = b"\2"*(length-rest)
    return pins


def trial(runner, name, layout, left, right, lags=None, *, reader="B", cables=(0, 0), wrong=None):
    rows = (*left, *right)
    slots = width(rows)
    if lags is None:
        lags = (0,)*len(rows)
    expected = census(left, right)
    model = predict(layout, left, right, lags, reader, cables)
    origin = START+model.origin
    images, wires, scripts, lead, release = board(layout, left, right, lags, reader, cables)
    length = max(plan.end for plan in scripts)
    traces, logs, report = bank.execute(runner, name, images, wires, scripts, length)
    # Read precisely two post-edge BUSY times before inspecting the waveforms.
    actual = [tr.stops() for tr in traces]
    require(all(len(xs) == 1 for xs in actual), "Expect one fall per device")
    stops = [xs[0] for xs in actual]
    c, e = stops[-2:]
    relative = c-origin, e-origin
    answer = layout.read(slots, *relative)
    require(stops[lead] == START+model.halt and max(stops) < release, "Reader did not finish")
    require((c-START, e-START) == model.falls, f"Observed {(c-START, e-START)} vs {model.falls}")
    for i, log in enumerate(logs):
        bank.receipt(log, TAG, tx=slots if i < len(rows) else 0)
        if i < len(rows) and i != lead:
            require(stops[i] == origin+lags[i]-1, f"Source stall {i}")
    for j, tr in enumerate(traces[-2:]):
        end = START+len(model.raw)
        match(j, "joint inputs", tr.column(19)[START:end], model.raw)
        match(j, "observer pins", tr.column(16, before=True)[START:end],
              observer_pins(layout.stride, model.hits[j], len(model.raw)))
    measured = tuple(sum(t < model.origin for t in xs) for xs in model.hits)
    require(measured == layout.bills(expected), "Incorrect data charge")
    if wrong is None:
        require(relative == layout.stops(expected, max(lags[:len(left)]), cables[0]),
                "Unexpected stop interval")
        require(answer == expected, "Wrong histogram")
    else:
        require(answer == wrong and answer != expected, "Expected a specific silent error")
    report.update(layout=asdict(layout), slots=slots, left=left, right=right, reader=lead,
                  lags=lags, cables=cables, origin=origin, stops=stops, release=release,
                  relative=relative, bills=measured, credits=layout.credits(slots),
                  expected=expected, answer=answer, nets=4, tx_bits=slots*len(rows), rx_bits=0,
                  commands=sum(1+len(im.words)+len(plan.frames)
                               for im, plan in zip(images, scripts, strict=True)),
                  frames=[[(t, req.packet) for t, req, _ in plan.frames] for plan in scripts],
                  wall=max(report["boot"])+length)
    return report


def paired(one, two):
    """Same commands, response bytes and timing. Only the TX operands can differ."""
    for key in ("programs", "packets", "boot", "release", "wall", "credits", "reader", "lags", "cables"):
        require(one[key] == two[key], f"Changed {key} between paired calendars")
    require(one["answer"] != two["answer"], "Insufficient input change")
    for left, right in zip(one["frames"], two["frames"], strict=True):
        for (at, frame), (other, changed) in zip(left, right, strict=True):
            require(at == other, "Data-dependent command time")
            if frame != changed:
                x, y = (decode_request(p) for p in (frame, changed))
                require(x.opcode == Opcode.EXCHANGE64 and x.logical >> 64 == y.logical >> 64,
                        "Changed control fields")


def overlap_small(runner):
    rows = []
    for word in ("00", "01", "10", "11"):
        rows.append(trial(runner, "overlap-one-"+word, Layout(2), (word[0],), (word[1],)))
    args = ("0101", "1101"), ("0110", "1111")
    rows.append(trial(runner, "overlap-early", Layout(3, False), *args))
    rows.append(trial(runner, "overlap-wide", Layout(3, False, 5), *args, (1, 0, 0, 1)))
    rows.append(trial(runner, "overlap-shift", Layout(2), *args, (0, 1, 1, 0)))
    return rows


def overlap_controls(runner):
    # Same skew and votes, changing the reader's membership can add a B match.
    data = Layout(2), ("011",), ("100",), (1, 0)
    good = trial(runner, "overlap-b", *data)
    bad = trial(runner, "overlap-a", *data, reader="A", wrong=(3, 0, 0, 0))
    # Delay only the marker coming back from C.
    full = Layout(2), ("111",), ("111",)
    edge = trial(runner, "overlap-edge", *full, cables=(3, 0))
    late = trial(runner, "overlap-late", *full, cables=(4, 0), wrong=(0, 1, 2, 0))
    require(edge["frames"] == late["frames"] and edge["packets"] == late["packets"] and
            edge["programs"] == late["programs"] and
            edge["stops"][-2] == late["stops"][-2] and edge["stops"][-1]+1 == late["stops"][-1],
            "Expected only one extra clock before the second fall")
    return [good, bad, edge, late]


def panel():
    """32 senders. Every veto is held by exactly one member of its pool."""
    def pool(mask):
        return tuple("".join("0" if j & mask and (j//4) % 16 == i else "1"
                             for j in range(66)) for i in range(16))

    a, b = pool(1), pool(2)
    changed = (a[0][:-1]+"1", *a[1:])
    return a, changed, b


def overlap_panel(runner):
    a, changed, b = panel()
    rows = [trial(runner, f"overlap-panel-{i}", Layout(6), left, b, (0, 1)*16)
            for i, left in enumerate((a, changed))]
    paired(*rows)
    return rows


def opposite():
    """Nearly every input position differs. The predicted E falls differ by four clocks."""
    yes, no = "1", "0"
    joint = yes*1023+no*962
    return (((joint,), (joint,)),
            ((yes*992+no*993,), (no*992+yes*991+no*2,)))


def overlap_scale(runner):
    rows = [trial(runner, f"overlap-scale-{i}", Layout(32), left, right)
            for i, (left, right) in enumerate(opposite())]
    paired(*rows)
    c, e = rows[0]["relative"]
    require(rows[1]["relative"] == (c, e+4), "One-credit separation")
    return rows
