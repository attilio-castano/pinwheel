"""Truth tables, finite slots, and unprojected fast/slow trajectories.

Use PYTHONPATH=scripts python3.12 -B -m collective.rectangle_trials tables
or replace tables with slots or pulses. Each table is its own partition.
"""

import argparse
import json
from hashlib import sha256
from itertools import product

from streaming_wire_cases import require

from .duplex_raw import simulate
from .rectangles import inequality, inner, labels, where
from .standing_trials import invoice
from .standings import Balance


def programs(b):
    yield "neq", inequality(b)
    yield "serial", inequality(b, True)
    for style in ("single", "dual", "mixed"):
        for m in range(1, (b//2 if style == "dual" else b)+1):
            yield f"{style}-{m}", inner(b, m, style)


def target(name, x, y):
    if name in ("neq", "serial"):
        return int(x != y)
    return (x & y).bit_count() % 2


def table(name, p):
    """Compare the requested table with the actual ordered listener fields."""
    n = labels(p.bits)
    qs, polls = p.install()
    work = n*n*(len(qs)+len(polls)+1) + 2*n*(len(qs)+p.width)
    require(work <= 50_000_000, "Table partition too large")
    sides = []
    for first in (True, False):
        data = [p.publish(x, first) for x in range(n)]
        require(len(set(data)) == n, "An input label was lost")
        sides.append(tuple(where(n, lambda i: t[int(not first)].test & data[i]) for t in qs))
    require(all(a.stop == b.stop == 1 and a.drive == b.drive == 0 and not (a.test | b.test) & 1
                for a, b in qs), "Stop bit used by a mask")
    require(tuple(zip(*sides, strict=True)) == p.boxes, "Compiler changed a rectangle")

    # A complete bit set is one row. Check each slot separately, then apply parity.
    digest = sha256()
    for x in range(n):
        row = 0
        for poll, group in zip(polls, p.groups, strict=True):
            banks = [0, 0]
            for k, mask in enumerate((poll.left, poll.right)):
                while mask:
                    bit = mask & -mask
                    i = bit.bit_length()-1
                    if sides[0][i] >> x & 1:
                        banks[k] |= sides[1][i]
                    mask ^= bit
            require(poll.select in (1, 3), "Unexpected selection")
            got = banks[0] if poll.select == 1 else banks[0] & banks[1]
            require(got == group.row(x), "Contact table")
            row ^= got
        require(row == where(n, lambda y: target(name, x, y)), "Target table")
        digest.update(row.to_bytes((n+7)//8, "little"))
    t = p.panel(0, 0).tape()
    return dict(operations=work, bits=p.bits, points=n*n, offers=len(qs), width=p.width,
                polls=len(polls), slots=t.active, close=t.close, devices=3*t.teams+6,
                digest=digest.hexdigest())


def tables(b=8):
    return {name: table(name, p) for name, p in programs(b)}


def slots(high=4):
    work = cases = 0
    for b in range(1, high+1):
        for name, p in programs(b):
            for x, y in product(range(labels(b)), repeat=2):
                panel = p.panel(x, y)
                t = panel.tape()
                work += t.teams*(t.active+1)
                require(work <= 50_000_000, "Slot budget")
                seq = tuple(t.run())
                require(int(t.table[t.total(seq)]) == target(name, x, y), "Wrong parity")
                for i, (u, v) in enumerate(p.boxes, 2):
                    match = (u >> x) & (v >> y) & 1
                    require(invoice(seq, i).relay-1 == match, "Listener result")
                cases += 1
    return dict(cases=cases, transitions=work)


def examples():
    for name, p in programs(8):
        if name in ("serial", "neq"):
            for y in (164, 165):
                yield f"{name}-{y}", p, 165, y, ()
        elif name in ("single-1", "dual-1", "dual-2", "single-2", "mixed-8"):
            for y in (51, 55):
                yield f"{name}-{y}", p, 165, y, ()
    for enable in (False, True):
        yield f"winner-{int(enable)}", inner(8, 1, "dual"), 165, 51, ((55, enable),)
    yield "hybrid", inner(7, 2), 85, 67, ()


def evaluate(name, p, x, y, more, panel, tape, trace):
    """Independent predicates on labels. Include a potential third publisher."""
    result = panel.check(tape, trace)
    chosen = max([y]+[z for z, enabled in more if enabled], key=lambda j: p.publish(j, False))
    require(result["winners"] == (p.publish(x, True), p.publish(chosen, False)), "Winner coding")
    want = target(name.split("-")[0], x, chosen)
    require(trace.answer == want, "Wrong table entry")
    start = 2+len(more)
    bits = tuple(Balance.read(tape, pair).relay-1 for pair in trace.dates[start:-1])
    require(bits == tuple(u >> x & v >> chosen & 1 for u, v in p.boxes), "Private hit")
    return dict(result, input=(x, chosen), bits=bits, width=p.width)


def pulses():
    res = {}
    work = 0
    for name, p, x, y, extra in examples():
        a = p.panel(x, y, extra)
        t = a.tape()
        work += t.teams*t.close
        require(work <= 50_000_000, "Raw port-tick budget")
        w = simulate(t)
        res[name] = dict(evaluate(name, p, x, y, extra, a, t, w), slots=t.active, groups=t.teams,
                         dates=w.dates, sample=w.sample, answer=w.answer, close=t.close,
                         wire=sha256(w.bus).hexdigest())
    return dict(cases=res, updates=work)


if __name__ == "__main__":
    tasks = (tables, slots, pulses)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", choices=[f.__name__ for f in tasks])
    task = parser.parse_args().trial
    print(json.dumps(next(f for f in tasks if f.__name__ == task)(), sort_keys=True))
