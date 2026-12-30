"""A connected cold start, refills and single-bit export on every party."""
from hashlib import sha256

from streaming_wire_cases import require

from . import bank
from .bank import Tap
from .compatibility import Roles
from .final_veto import (BOOT, DRAIN, cold, deadline, decision, images, offers, predict,
                         ticks, word)


def wiring(r):
    """D from O0 and N1. Private Y = N0, V = A0 and Z = O1."""
    d = tuple(Tap(4*i+j, j) for i in range(r) for j in range(2))
    return tuple(pair for i in range(0, 4*r, 4)
                 for pair in (((), ()), ((Tap(i+2, 0),), ()),
                              (d, (Tap(i+1, 0),)), (d, (Tap(i, 1),))))


def script(plans, c, base, tag, period, deadline, phases):
    k = c.width
    for i, row in enumerate(c.items):
        local = plans[4*i:4*i+4]
        start = base+phases[i]
        bank.launch(local, [k, k, 1, 1], start)
        o, n, a, r = local
        bank.supply(o, tag, start, word(row, "2"), period)
        bank.supply(n, tag, start, word(row, "0"), period)
        for plan in local:
            bank.close(plan, tag, start+deadline(k), int(plan is r))
    end = max(p.end for p in plans)
    require(end == base+max(phases)+deadline(k)+DRAIN, "TX service changes completion")
    return end


def match(i, field, actual, expected):
    if actual != expected:
        t = next(j for j, (x, y) in enumerate(zip(actual, expected, strict=True)) if x != y)
        raise RuntimeError(f"Chip {i} at pre-edge {t}: {field} {actual[t]}, expected {expected[t]}")


def inspect(traces, logs, c, base, stop, tag, w, bits):
    k = c.width
    answers = []
    for i, (pt, log) in enumerate(zip(traces, logs, strict=True)):
        padding = stop-base-len(w.drives[i])
        require(padding >= 0, "Trace extends beyond RELEASE")
        expected = w.drives[i]+bytes([int(i%4 == 2)])*padding
        match(i, "drive", pt.column(16, True)[base:stop], expected)
        tail = 2 if i%4 == 1 else 3
        match(i, "raw", pt.column(19)[base:stop], w.raw[i]+bytes([tail])*padding)
        done = [x-base for x in pt.stops() if base <= x < stop]
        require(done == [w.stopped[i]], f"Chip {i} stop {done}, expected {w.stopped[i]}")
        tx, rx = k if i%4 < 2 else 0, int(i%4 == 3)
        answer = bank.receipt([x for x in log if x.tag == tag], tag, tx, rx)
        if rx:
            require(answer == bits[i//4], "Wrong host result")
            answers.append(answer)
    return dict(items=c.items, base=base, tag=tag, rx=answers, expected=c.answer(),
                union=offers(c), hits=w.hits, stopped=w.stopped, elapsed=stop-base,
                line_sha256=sha256(w.line).hexdigest())


def check_run(runner, name, cases, programs, wires, phases, period, deadline, model):
    plans = bank.plans(programs)
    base, jobs = 0, []
    for j, c in enumerate(cases):
        tag = 65537+j
        require(len(phases) == len(c.items), "Party count changed")
        stop = script(plans, c, base, tag, period, deadline, phases)
        jobs.append((c, base, stop, tag, *model(c, j == 0)))
        base = stop
    pts, logs, report = bank.execute(runner, name, programs, wires, plans, base, joined=True)
    require(set(report["boot"]) == {BOOT}, "Cold boot length")
    results = [inspect(pts, logs, *job) for job in jobs]
    report.update(cases=results, wall=base+BOOT, commands=sum(len(log)+6 for log in logs))
    return report


def run(runner, name, cases, *, marker=True):
    r = len(cases[0].items)

    def model(c, first):
        w = predict(c, first=first) if marker else ticks(c, marker=False, first=first)
        bit = w.line[decision(c.width)]
        require(bool(bit) == c.answer() if marker else bool(bit) != c.answer(), "Wrong control")
        return w, str(bit)*r

    report = check_run(runner, name, cases, images(r, marker=marker), wiring(r), (0,)*r,
                       4, deadline, model)
    report["marker"] = marker
    return report


def final_veto(runner):
    rows = [("0", "1"), ("2", "0"), ("1", "1"), ("111", "100"),
            ("101", "120"), ("0"*64, "2"*64), ("0"*65, "2"*64+"1"),
            ("1"*130, "0"*130), ("0"*130, "0"*130)]
    return [run(runner, "final-veto", list(map(Roles, rows)))]


def final_control(runner):
    return [run(runner, "final-late", [Roles(("10", "11"))], marker=False)]


def distributed(k=4096, fail=True):
    """31 parties. Every column is one of the 32 positive witnesses
    except for a private last need in the negative version."""
    require(k % 32 == 0 and 32 <= k <= 65535, "Expected a multiple of 32")
    rows = tuple("".join("1" if j%32 == 31 else "2" if j%32 == i else "0"
                         for j in range(k)) for i in range(31))
    if fail:
        rows = (*rows[:-1], rows[-1][:-1]+"0")
    return Roles(rows)


def crossover(runner):
    c = distributed()
    report = run(runner, "all-clocks", [c])
    require(not c.answer() and report["wall"] == cold(c.width) < 5*c.width+1,
            "Does not beat serial broadcast")
    return [report]
