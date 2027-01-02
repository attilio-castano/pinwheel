"""Compare the two public votes before and after sharing the zero case.

Run PYTHONPATH=scripts python3.12 -B -m collective.axes_trials tables,
slots or pulses. The incorrect two-bit trace is deliberately included.
"""

import argparse
import json
from hashlib import sha256
from itertools import product

from streaming_wire_cases import require

from .axes import axes
from .duplex_raw import simulate
from .rectangle_trials import evaluate, table
from .rectangles import inner, labels


def banks(d, x, y):
    first = ((x & y) & ((1 << d)-1)).bit_count() % 2
    second = ((x & y) >> d).bit_count() % 2
    return (first | second) + 2*int(not (first & second))


def expanded(p):
    group, = p.groups

    def lookup(boxes, x):
        out = 0
        for left, right in boxes:
            if left >> x & 1:
                out |= right
        return out
    return [(lookup(group.early, x), lookup(group.late, x)) for x in range(labels(p.bits))]


def tables():
    results = {}
    for b, d in [(b, d) for b in range(2, 6) for d in range(1, b)]+[(8, 4)]:
        n = labels(b)
        p = axes(b, d)
        entry = table("axes", p)
        counts = expanded(p)
        if d == b//2:
            require(counts == expanded(inner(b, 1, "dual")), "Bank disagreement")
        for x, (u, v) in enumerate(counts):
            for y in range(n):
                require((u >> y & 1)+2*(v >> y & 1) == banks(d, x, y), "Axis disagreement")
        results[f"{d}+{b-d}"] = entry
    return results


def slots():
    transitions = cases = 0
    for b in range(2, 5):
        for d in range(1, b):
            p = axes(b, d)
            for x, y in product(range(labels(b)), repeat=2):
                t = p.panel(x, y).tape()
                transitions += (t.active+1)*t.teams
                require(transitions <= 50_000_000, "Slot budget")
                seq = tuple(t.run())
                require(seq[-2].answer == banks(d, x, y) and
                        int(t.table[t.total(seq)]) == (x & y).bit_count() % 2,
                        "Wrong slot answer")
                cases += 1
    return dict(cases=cases, transitions=transitions)


def examples():
    for corrected in (False, True):
        yield f"corner-{int(corrected)}", axes(2, corrected=corrected), 2, 3, ()
    for x, y in ((165, 51), (165, 55), (0, 0), (0, 255), (15, 255), (255, 15)):
        yield f"axes-{x}-{y}", axes(8), x, y, ()
    for enabled in (False, True):
        yield f"gain-{int(enabled)}", axes(8), 165, 51, ((55, enabled),)


def checked(name, p, x, y, extra, panel, t, raw):
    if name == "corner-0":
        r = panel.check(t, raw)
        require(raw.answer == 0 and r["offers"] == (1,), "Missing two-bit counterexample")
        return dict(r, wrong=True, correct=1)
    r = evaluate(name, p, x, y, extra, panel, t, raw)
    require(r["offers"] == (banks(p.bits//2, *r["input"]),), "Wrong bank values")
    return r


def pulses():
    res = {}
    work = 0
    for name, p, x, y, extra in examples():
        a = p.panel(x, y, extra)
        t = a.tape()
        work += t.teams*t.close
        require(work <= 50_000_000, "Port-tick budget")
        raw = simulate(t)
        res[name] = dict(checked(name, p, x, y, extra, a, t, raw), slots=t.active,
                         groups=t.teams, sample=raw.sample, answer=raw.answer, dates=raw.dates,
                         close=t.close, wire=sha256(raw.bus).hexdigest())
    return dict(cases=res, updates=work)


if __name__ == "__main__":
    tasks = (tables, slots, pulses)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", choices=[f.__name__ for f in tasks])
    task = parser.parse_args().trial
    print(json.dumps(next(f for f in tasks if f.__name__ == task)(), sort_keys=True))
