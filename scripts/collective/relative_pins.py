"""Exercise the relative decoder with uncalibrated static digital paths."""
from streaming_wire_cases import require

from . import bank
from .bank import Tap
from .counting import BOOT, width
from .relative import (START, common, deadline, decode, listener, sender,
                       static, statistics, tail, trace, verify)
from .run_pins import SHORT


def paths(r, depth):
    return tuple(tuple((i*j+j+i) % 2 for j in range(r))+(i % 2,) for i in range(depth))


def wiring(r, delays):
    wires = [((), ())]*r
    for i, row in enumerate(delays):
        require(len(row) == r+1, "Need one path from each source")
        x = tuple(Tap(j, pin, row[j]) for j in range(r) for pin in (0, 1))
        y = (Tap(r+i-1, 0, row[-1]),) if i else ()
        wires.append((x, y))
    return wires


def run(runner, name, rows, delays, *, wrong=None, narrow=False):
    r, k, depth = len(rows), width(rows), len(delays)
    margin = 0 if wrong is None else 16
    wave = trace(rows, depth, static(delays), margin=margin, narrow=narrow)
    expected = statistics(common(rows), depth)
    if wrong is None:
        verify(rows, wave)
    images = (sender(narrow),)*r + (listener(),)*depth
    plans = bank.plans(images)
    tag = 65537
    for i, p in enumerate(plans):
        bank.launch([p], [k+1], 0 if i < r else START)
        if i < r:
            bank.supply(p, tag, 0, rows[i]+"0", 5)
            bank.close(p, tag, tail(k))
        else:
            bank.close(p, tag, deadline(k, depth)+1+margin)
    end = max(p.end for p in plans)
    traces, logs, report = bank.execute(runner, name, images, wiring(r, delays), plans, end)
    stops = []
    for i, (tr, log) in enumerate(zip(traces, logs, strict=True)):
        bank.receipt(log, tag, k+1 if i < r else 0)
        stop = tr.stops()
        if i < r:
            require(stop == [tail(k)-1], "Sender end")
            continue
        j = i-r
        n = len(wave.data[j])
        require(tr.column(19)[:n] == wave.data[j], f"Data at listener {j}")
        require(tr.column(16, True)[:n] == wave.drives[j], f"Release at listener {j}")
        require(stop == [wave.stops[j]], "Drain prediction")
        stops.append(stop[0])
    actual = decode(k, stops)
    if wrong is None:
        require(actual == expected, "Wrong relative counts")
    else:
        require(actual == wrong != expected, "Expected an undetected error")
    report.update(rows=rows, delays=delays, slots=k, narrow=narrow, reference=expected, stopped=stops,
                  decoded=actual, wall=BOOT+end, commands=sum(3+len(log) for log in logs))
    return report


def relative(runner):
    return [run(runner, "gap-zero", SHORT, ((0, 0, 0),)*5),
            run(runner, "gap-one", SHORT, ((0, 1, 1),)*5),
            run(runner, "gap-skew", SHORT, paths(2, 5)),
            run(runner, "gap-empty", ("0"*17, "1"*17), paths(2, 8)),
            run(runner, "gap-full", ("1"*17, "1"*17), paths(2, 8))]


def relative_controls(runner):
    return [run(runner, "gap-two", ("1111111", "0011000"),
                ((0, 0, 0), (2, 0, 0), (0, 0, 0)), wrong=(2, 0, 0)),
            run(runner, "gap-narrow", SHORT, ((1, 1, 0), (0, 0, 1), (0, 0, 0)),
                wrong=(5, 3, 2), narrow=True)]


def relative_large(runner):
    k, r, depth = 1023, 6, 16
    rows = tuple("".join("0" if j % 19 == i or (j*j+3*i) % 83 == 1 else "1"
                         for j in range(k)) for i in range(r))
    return [run(runner, "gap-many", rows, paths(r, depth))]
