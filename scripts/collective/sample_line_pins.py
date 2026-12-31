"""Four-clock TX, one pin per sender, one raw input per observer.

No observer drives the shared line. Observer drive pins provide an
independent check of the predicted hit times, even for the last credit.
"""
from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import Opcode, decode_request
from streaming_wire_cases import require

from . import bank, sample_line
from .counting import width
from .feedback_pins import START
from .final_pins import match
from .lanes import TAG
from .overlap_pins import observer_pins
from .programs import HALT


def sender():
    tx = Cell(high_cycles=2, transmit=True, tx_enable_mode=True, tx_invert=True)
    return lower([Instruction("stream", tx), HALT], idle_enabled=1)


def observer(stride):
    listening = Cell(high_cycles=stride-3, high_enabled=1)
    return lower([Instruction("stream", listening, Guard(1, 0)), HALT], idle_enabled=2)


def trial(runner, name, words, lags, strides, budgets, drain):
    model = sample_line.predict(words, lags, strides, budgets, drain)
    n, senders, readers = width(words), len(words), len(strides)
    line = tuple(bank.Tap(i, 0) for i in range(senders))
    inputs = [((), ())]*senders+[(line, ())]*readers
    programs = [sender()]*senders+[observer(s) for s in strides]
    scripts = bank.plans(programs)
    bank.launch(scripts, (n,)*senders+budgets, 0)
    for plan, word, lag in zip(scripts[:senders], words, lags, strict=True):
        bank.supply(plan, TAG, 0, word, 4, skew=lag)
    release = START+len(model.low)
    for plan in scripts:
        bank.close(plan, TAG, release)
    length = max(plan.end for plan in scripts)
    traces, replies, report = bank.execute(runner, name, programs, inputs, scripts, length)
    dates = [tr.stops() for tr in traces]
    require(all(len(ds) == 1 for ds in dates), "Expected one BUSY fall per device")
    stops = tuple(ds[0] for ds in dates)
    origin = START+model.origin
    relative = tuple(t-origin for t in stops[senders:])
    require(relative == model.relative and max(stops) < release, "Unexpected finish")
    for i, (tr, log) in enumerate(zip(traces, replies, strict=True)):
        bank.receipt(log, TAG, tx=n if i < senders else 0)
        if i < senders:
            require(stops[i] == origin+lags[i]-1, f"Source stall on {i}")
            expected = sample_line.drive(words[i], lags[i], len(model.low))
        else:
            j = i-senders
            match(i, "shared data", tr.column(19)[START:release], bytes(3-b for b in model.low))
            expected = observer_pins(strides[j], model.hits[j], len(model.low))
        match(i, "enables", tr.column(16, before=True)[START:release], expected)
    counts = tuple(sum(t < model.origin for t in row) for row in model.hits)
    report.update(senders=senders, strides=strides, budgets=budgets, lags=lags,
                  stops=stops, origin=origin, relative=relative, hits=counts, nets=1,
                  tx_bits=senders*n, rx_bits=0, release=release, wall=max(report["boot"])+length,
                  commands=sum(1+len(im.words)+len(plan.frames)
                               for im, plan in zip(programs, scripts, strict=True)),
                  frames=[[(t, req.packet) for t, req, _ in plan.frames] for plan in scripts])
    return report


def paired(one, two):
    """No motion or control fields changed. All returned packets agree."""
    for field in ("programs", "packets", "boot", "strides", "budgets", "lags", "origin",
                  "release", "wall", "commands", "tx_bits", "rx_bits", "senders"):
        require(one[field] == two[field], f"Changed {field} between calendars")
    require(one["expected"] != two["expected"], "Expected a different joint answer")
    differences = 0
    for first, second in zip(one["frames"], two["frames"], strict=True):
        for (date, packet), (other, changed) in zip(first, second, strict=True):
            require(date == other, "Input-dependent clock")
            if packet != changed:
                a, b = decode_request(packet), decode_request(changed)
                require(a.opcode == Opcode.EXCHANGE64 and a.logical >> 64 == b.logical >> 64,
                        "Input-dependent control field")
                differences += 1
    require(differences, "No TX changes")
    return differences
