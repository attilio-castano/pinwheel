"""Pin check for the weighted calendar. Sources transmit only.

No host acknowledgment, sample or conditional refill is used to find
a result. Both post-edge BUSY timestamps are read from the traces.
"""
from streaming_ready_compile import Cell, Instruction, lower
from streaming_wire_cases import require

from . import bank, bursts
from .feedback_pins import START, programs
from .lanes import TAG
from .programs import HALT
from .ring_pins import pulses
from .runs import common


def source():
    return lower([Instruction("stream", Cell(low_cycles=3, high_cycles=4,
                 transmit=True, tx_enable_mode=True, low_enabled=1)), HALT], idle_enabled=1)


def trial(runner, name, rows, *, adjust=(0, 0), wrong=None):
    joint = common(rows)
    r, k = len(rows), len(joint)
    words = tuple(map(bursts.encode, rows))
    n = len(words[0])
    origin = START//2+4*n
    close = origin+bursts.latest(k)+1
    budgets = tuple(x+y for x, y in zip(bursts.credits(k), adjust, strict=True))
    clocks = (1,)*r+(2, 2)
    images = (source(),)*r+programs()[2:]
    line = tuple(bank.Tap(i, 0) for i in range(r))
    wires = [((), ())]*r+[(line, (bank.Tap(r+1, 0),)), (line, (bank.Tap(r, 0),))]
    scripts = bank.plans(images)
    bank.launch(scripts, (n,)*r+budgets, 0)
    for p, word in zip(scripts[:r], words, strict=True):
        bank.supply(p, TAG, 0, word, 8)
        bank.close(p, TAG, START+8*n)
    for p in scripts[r:]:
        bank.close(p, TAG, close)
    length = max(p.end*period for p, period in zip(scripts, clocks, strict=True))
    length += length % 2
    traces, replies, report = bank.execute(runner, name, images, wires, scripts, length, periods=clocks)
    for i, (tr, log) in enumerate(zip(traces, replies, strict=True)):
        bank.receipt(log, TAG, n if i < r else 0)
        require(len(tr.stops()) == 1, "Expected one completion per chip")
        if i < r:
            require(tr.stops() == [START+8*n-1], "Source stall")

    # Decode from the two public edges before checking any internal prediction.
    stops = tuple(tr.stops()[0] for tr in traces[r:])
    delays = tuple(t-origin for t in stops)
    result = bursts.decode(k, *delays)
    expected = bursts.statistics(joint)
    if wrong is None:
        require(adjust == (0, 0) and result == expected, "Wrong calendar result")
    else:
        require(result == wrong and result != expected, "Missing credit failure")

    # Cross-check the entire waveform by scheduling guard pulses, independent
    # of the finite-state and timing formulas.
    raw, u, v, before, ends = pulses((bursts.encode(joint), "1"*n), 11, budgets, length//2)
    require(stops == tuple(START//2+t for t in ends), "Wrong guard pulse timing")
    for tr, other in zip(traces[r:], (v, u), strict=True):
        seen = tr.column(19)[START//2:]
        require(seen == bytes(a+2*b for a, b in zip(raw, other, strict=True)), "Wrong input")
    q, windows, last = expected
    require(before == (2+6*k-q-windows+last, 2+3*k-windows), "Wrong transition charge")
    report.update(rows=rows, budgets=budgets, adjust=adjust, counts=before,
                  origin=origin, stops=stops, delays=delays, result=result, expected=expected,
                  bits=n, periods=clocks, close=close,
                  wall=length+max(a*b for a, b in zip(report["boot"], clocks, strict=True)),
                  commands=sum(1+len(im.words)+len(log)
                               for im, log in zip(images, replies, strict=True)))
    return report


EXAMPLE = ("1110111", "1111101")


def calendars(runner):
    cases = (EXAMPLE, ("1110111", "1111100"), ("0111111", "0111111"),
             ("0",), ("1",), ("1010101", "1111111", "1010111"))
    return [trial(runner, f"calendar-{j}", rows) for j, rows in enumerate(cases)]


def calendar_controls(runner):
    return [trial(runner, "calendar-c", EXAMPLE, adjust=(-1, 0), wrong=(4, 3, 1)),
            trial(runner, "calendar-e", EXAMPLE, adjust=(0, -1), wrong=(6, 2, 1))]
