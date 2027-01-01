"""Finite and raw-clock checks of standings, simultaneous plans and selective counts.

Run with PYTHONPATH=scripts python3.12 -B -m collective.standing_trials slots
or replace 'slots' by 'masks', 'plans', 'pulses' or 'faults'.
"""

import argparse
import json
from dataclasses import replace
from hashlib import sha256
from itertools import combinations_with_replacement, permutations, product

from streaming_wire_cases import require

from .assignment import Plan, parity_mask
from .duplex import Action
from .duplex_raw import simulate
from .standing_cases import market, ranks64, small, trio
from .standings import Balance, Contest, Provider, Query, listener_cost, provider_cost


def invoice(seq, i):
    return Balance(sum((s.left | s.right) >> i & 1 for s in seq[:-1]),
                   sum(s.phase[i] == 0 for s in seq[:-1]))


def slots(d=3):
    """All subsets, all horizons, every prefix. Basis signatures at fixed horizon."""
    m = 1 << d
    seen = {}
    runs = checks = 0
    for k, active in product(range(m+1), range(1 << m)):
        roster = tuple(Provider(x, bool(active >> x & 1), h)
                       for x in range(m) for h in range(d+1))
        order = tuple(x for x in reversed(range(m)) if active >> x & 1)[:k]
        c = Contest(d, k, roster)
        tape = c.tape()
        seq = tuple(tape.run())
        require(c.public(tuple(s.answer for s in seq)) == order and
                tape.total(seq) == d*k+len(order), "Order")
        runs += 1
        for i, p in enumerate(roster):
            b = invoice(seq, i)
            checks += 1
            require(b == provider_cost(p, d, order) and p.read(b) == p.expect(d, order), "Rank")
            if p.enabled and p.prefix == 0:
                # Read the basis for arbitrary silence programs directly
                # from mute states. Each zero at a live entry is an
                # independent possible reduction of relay charges.
                reached = tuple(not s.phase[i] for s in seq[:-1])
                zeros = tuple(reached[j*(d+1)+a] for j in range(k)
                              for a in range(d) if not (p.key >> (d-a-1)) & 1)
                # With no silences every live entry would speak.
                signature = (1+sum(reached[:-1]), b.detector, zeros)
                ranks = tuple(roster[v].read(invoice(seq, v)) for v in range(i, i+d+1))
                pair = seen.setdefault((p.key, k), ({}, {}))
                for forward, a, v in ((pair[0], signature, ranks), (pair[1], ranks, signature)):
                    require(forward.setdefault(a, v) == v, "Observation classes differ")
    return dict(runs=runs, charges=checks, classes=sum(len(s) for s, _ in seen.values()))


def masks(high=4):
    votes = exact = 0
    for d in range(1, high+1):
        queries = tuple((Query(t, u),) for t, u in product(range(1 << d), repeat=2))
        for y in range(1 << d):
            c = Contest(d, 1, (Provider(y),), queries)
            seq = tuple(c.tape().run())
            for i, qs in enumerate(queries):
                require(invoice(seq, 1+i) == listener_cost(qs, d, (y,)), "First selected hit")
                votes += 1
        for y in range(d):
            for subset in range(1 << d):
                one = 1 << y
                port = ((parity_mask(d, subset),),)
                seq = tuple(Contest(d, 1, (Provider(one),), port).tape().run())
                require((invoice(seq, 1).relay-1) % 2 == bool(subset & one), "Parity")
                exact += 1
    return dict(votes=votes, parity=exact)


def plans(d=4, k=4):
    """Minimize independently over all matchings of indexed units, including padding."""
    m = k+1
    small = list(combinations_with_replacement(range(1, d+1), k))
    choices = tuple(permutations(range(m), k))
    problems = attempts = 0
    for levels in combinations_with_replacement(range(1, d+2), m):
        # These rows are abstract level codes, with repetitions.
        # Concrete ID bits are checked in the raw-clock experiments.
        order = tuple(1 << (d-x) for x in levels[:k] if x <= d)
        for asks in small:
            q = Plan(d, asks)
            short, excess, absolute = (d*k,)*3
            for assignment in choices:
                v = [levels[i]-p for i, p in zip(assignment, asks, strict=True)]
                short = min(short, sum(max(x, 0) for x in v))
                if m-1 not in assignment:
                    excess = min(excess, sum(max(-x, 0) for x in v))
                    absolute = min(absolute, sum(map(abs, v)))
                attempts += 1
            require(q.read(listener_cost(q.queries, d, order)) == (short, excess, absolute)
                    == q.expect(order), "Independent optimum")
            problems += 1
    return dict(instances=problems, assignments=attempts)


def pulses():
    rows = list(small())+[(v, trio(v)) for v in ("none", "drive", "test")]
    rows += [(f"{name}-{j}", case(bool(j))) for name, case in (("rank", ranks64),
                                                              ("market", market)) for j in range(2)]
    checks = {}
    work = 0
    for name, board in rows:
        tape = board.contest.tape()
        work += tape.teams*tape.close
        require(work <= 50_000_000, "Raw update budget")
        r = simulate(tape)
        checks[name] = dict(board.check(tape, r), wire=sha256(r.bus).hexdigest(),
                            slots=tape.active, close=tape.close, answer=r.answer,
                            sample=r.sample, dates=r.dates, groups=tape.teams)
    require(len({checks[n]["wire"] for n in ("none", "drive", "test")}) == 1, "Public change")
    return dict(cases=checks, updates=work)


def broken():
    for swap, keep, keys in ((True, 3, (0, 1)), (False, 2, (0, 1)), (False, 1, (0, 2))):
        c = Contest(2, 2, (Provider(keys[0]), Provider(keys[1], keep != 2)), covered=False)
        t = c.tape()
        if swap:
            acts = tuple(Action(a.b, a.a, a.e, a.d, 2*(a.keep & 1)+(a.keep >> 1))
                         for a in t.actions)
            u = replace(t, actions=acts, select=tuple(2*(x & 1)+(x >> 1) for x in t.select))
            yield "reverse", t, u
        else:
            i = 1 if keep == 2 else 2
            acts = list(t.actions)
            acts[i] = replace(acts[i], keep=keep)
            yield f"keep-{keep}", t, replace(t, actions=tuple(acts))
    t = trio().contest.tape()
    acts = list(t.actions)
    acts[0] = replace(acts[0], d=acts[0].d | 1 << 4)
    yield "retire", t, replace(t, actions=tuple(acts))


def faults():
    rows = {}
    for name, t, u in broken():
        a, b = simulate(t), simulate(u)
        x, y = a.check(t), b.check(u)
        require((a.dates[4] != b.dates[4] and x == y) if name == "retire" else x != y,
                "Missing counterexample "+name)
        rows[name] = dict(before=x, after=y, true=a.dates, changed=b.dates)
    board = trio()
    t = board.contest.tape()
    for y, x, m, v in product(range(3), range(3), range(3), range(3)):
        key = f"{y}{x}{m}{v}"
        try:
            b = simulate(t, y_delay=y, x_delay=x, marker_lag=m, table_lag=v)
            board.check(t, b, m)
            rows[key] = "correct"
        except RuntimeError as exc:
            rows[key] = str(exc)
    return rows


if __name__ == "__main__":
    tasks = (slots, masks, plans, pulses, faults)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", choices=[f.__name__ for f in tasks])
    name = parser.parse_args().trial
    print(json.dumps(next(f for f in tasks if f.__name__ == name)(), sort_keys=True))
