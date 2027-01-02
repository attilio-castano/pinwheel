"""Terminal readout with a fixed host schedule. Sources transmit only.

No host acknowledgment, sample or conditional refill is used to find
a result. Both post-edge BUSY timestamps are read from the traces.
"""
from streaming_ready_compile import Cell, Instruction, lower
from streaming_wire_cases import require

from . import bank, bursts, drain, feedback
from .counting import width
from .feedback_pins import START, programs
from .lanes import TAG
from .programs import HALT
from .ring import Ring
from .ring_pins import pulses
from .runs import common


def source():
    return lower([Instruction("stream", Cell(low_cycles=3, high_cycles=4,
                 transmit=True, tx_enable_mode=True, low_enabled=1)), HALT], idle_enabled=1)


def transfer(runner, name, words, budgets, deadline):
    """Transmit without RX, then timestamp the falling BUSY edges.

    The host needs only the public length, budgets and deadline to
    schedule all transactions. Each private stream goes to its own pin.
    """
    r, n = len(words), width(words)
    require(all(w.startswith("1") for w in words), "Missing launch symbol")
    origin = START//2+4*n
    close = origin+deadline+1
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

    # Timestamp the two public edges before checking any internal prediction.
    stops = tuple(tr.stops()[0] for tr in traces[r:])
    delays = tuple(t-origin for t in stops)
    require(min(delays) >= 0 and max(delays) <= deadline, "Unexpected completion time")

    # Cross-check the entire waveform by scheduling guard pulses, independent
    # of the finite-state and timing formulas.
    raw, u, v, before, ends = pulses((common(words), "1"*n), 11, budgets, length//2)
    require(stops == tuple(START//2+t for t in ends), "Wrong guard pulse timing")
    for tr, other in zip(traces[r:], (v, u), strict=True):
        seen = tr.column(19)[START//2:]
        require(seen == bytes(a+2*b for a, b in zip(raw, other, strict=True)), "Wrong input")
    report.update(budgets=budgets, counts=before, origin=origin, stops=stops, delays=delays,
                  bits=n, periods=clocks, close=close,
                  wall=length+max(a*b for a, b in zip(report["boot"], clocks, strict=True)),
                  commands=sum(1+len(im.words)+len(log)
                               for im, log in zip(images, replies, strict=True)))
    return report


def trial(runner, name, rows, *, adjust=(0, 0), wrong=None):
    k = width(rows)
    words = tuple(map(bursts.encode, rows))
    budgets = tuple(x+y for x, y in zip(bursts.credits(k), adjust, strict=True))
    report = transfer(runner, name, words, budgets, bursts.latest(k))
    result = bursts.decode(k, *report["delays"])
    expected = bursts.statistics(common(rows))
    if wrong is None:
        require(adjust == (0, 0) and result == expected, "Wrong calendar result")
    else:
        require(result == wrong and result != expected, "Missing credit failure")
    q, windows, last = expected
    require(report["counts"] == (2+6*k-q-windows+last, 2+3*k-windows), "Wrong transition charge")
    report.update(rows=rows, adjust=adjust, result=result, expected=expected)
    return report


EXAMPLE = ("1110111", "1111101")


def calendars(runner):
    cases = (EXAMPLE, ("1110111", "1111100"), ("0111111", "0111111"),
             ("0",), ("1",), ("1010101", "1111111", "1010111"))
    return [trial(runner, f"calendar-{j}", rows) for j, rows in enumerate(cases)]


def calendar_controls(runner):
    return [trial(runner, "calendar-c", EXAMPLE, adjust=(-1, 0), wrong=(4, 3, 1)),
            trial(runner, "calendar-e", EXAMPLE, adjust=(0, -1), wrong=(6, 2, 1))]


def common_setup():
    """Search one representative per (state, C spent, E spent).

    Retain the first word in binary order. After the four-symbol
    header all paths start in phase zero, having paid two on each
    guard. Target the collisions from Drain.share on all 36 rows.
    """
    states, moves = feedback.graph()
    cost = [[Ring(1).counted(str(z), s)[2] for s in states] for z in (0, 1)]
    layer = {(0, 2, 2): ""}
    for _ in range(30):
        after = {}
        answers = {}
        for (i, c, e), word in layer.items():
            row = drain.ROWS[i]
            l, r = row.invert(59+row.key, 70+row.key)
            words = answers.setdefault((c+l, e+r), {})
            words[i] = feedback.PREFIX+word
            if len(words) == len(states):
                return (c+l, e+r), tuple(words[j] for j in range(len(states)))
            for z in (0, 1):
                u, v = cost[z][i]
                after.setdefault((moves[z][i], c+u, e+v), word+str(z))
        layer = after
    raise RuntimeError("No common launch")


def aliases(runner):
    budgets, words = common_setup()
    require(budgets == (29, 16) and width(words) == 34, "Unexpected setup")
    states, _ = feedback.graph()
    reports = []
    for i, w in enumerate(words):
        rep = transfer(runner, f"alias-{i:02}", (w,), budgets, 81)
        x, y = rep["delays"]
        answer = drain.decode(x, y, drain.FULL)
        end, _, cost = Ring(1).counted(w[1:], feedback.FIRST)
        require(end == states[i] and rep["counts"] == cost, "Wrong state or counts")
        key = drain.ROWS[i].key
        require((x, y) == (59+key, 70+key), "Wrong timing class")
        credits = tuple(a-b for a, b in zip(budgets, cost, strict=True))
        require(drain.decode(x, y, (i,)) == (i, *credits), "Wrong reserves within a class")
        require((answer == (i, *credits)) == (i in drain.FULL), "Unexpected identification")
        rep.update(word=w, row=i, key=key, reserves=credits, result=answer)
        reports.append(rep)
    require(len({r["delays"] for r in reports}) == 12, "Wrong number of timing classes")
    return reports
