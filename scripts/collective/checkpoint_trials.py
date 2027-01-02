"""Finite and raw checks of ordered questions, rank preservation and contingent dispatch.

Use PYTHONPATH=scripts python3.12 -B -m collective.checkpoint_trials rows
or substitute 'orders', 'pairs' or 'pulses'.
"""

import argparse
import json
from hashlib import sha256
from itertools import product

from streaming_wire_cases import require

from .assignment import encode
from .checkpoints import Panel, Poll, diagnose
from .duplex_raw import simulate
from .standing_trials import invoice
from .standings import Balance, Contest, Provider, Query, listener_result


def rows(high=3):
    """All tests, drives, stops, winning labels, and a missing row."""
    checks = transitions = 0
    for d in range(high+1):
        keys = range(1 << d)
        queries = tuple((Query(*v),) for v in product(keys, repeat=3))
        for y in range(-1, len(keys)):
            order = (y,) if y >= 0 else ()
            t = Contest(d, 1, (Provider(max(y, 0), y >= 0),), queries).tape()
            transitions += t.teams*(t.active+1)
            require(transitions <= 50_000_000, "Too many transitions")
            seq = tuple(t.run())
            for i, qs in enumerate(queries, 1):
                out = listener_result(qs, d, order)
                require(invoice(seq, i) == out.balance and (not seq[-2].phase[i]) == out.passed,
                        "Event or position mismatch")
                checks += 1
    return dict(checked=checks, transitions=transitions)


def orders(d=3):
    """Each key has tied providers. All prefix lengths, a table, and three votes."""
    n = 1 << d
    checks = transitions = spare = 0
    for mask, k in product(range(1 << n), range(n+1)):
        labels = [x for x in reversed(range(n)) if mask >> x & 1]
        wins = tuple(labels[:k])
        truth = "".join(str((j ^ (j >> 1)) & 1) for j in range(k+1))
        ps = tuple(Provider(x, bool(mask >> x & 1), i if i <= d else 0, truth if i > d else "")
                   for x in range(n) for i in range(d+2))
        listen = ((Query(0, 0),)*k, (Query(0, 0, 1),)*k)
        c = Contest(d, k, ps, listen)
        base = c.tape()
        before = tuple(base.run())
        transitions += base.teams*(base.active+1)
        spare += len(labels) > k
        for public in (False, True):
            polls = (Poll(1), Poll(2), Poll(3, select=3))
            p = Panel(c, polls, backup=public)
            t = p.tape()
            transitions += t.teams*(t.active+1)
            require(transitions <= 50_000_000, "Too many transitions")
            seq = tuple(t.run())
            b = 2*int(public and len(labels) > k)
            require(tuple(s.answer for s in seq[-4:]) == (1+b, int(not k)+b, 1+b, 0),
                    "Backup vote")
            require(t.total(seq) == t.active-3+1+int(not k)+bool(b), "Masked address")
            for i, z in enumerate(ps):
                r, u = invoice(before, i)
                after = invoice(seq, i)
                delta = 3*int(public and z.enabled and z.key not in wins)
                require(after == Balance(r+delta, u+delta) and z.read(after) == z.expect(d, wins),
                        "Rank damaged")
                checks += 1
    return dict(checked=checks, transitions=transitions, excess=spare)


def pairs(d=4):
    """Every two-row question on d-1 data positions, all active pairs, terminal ID."""
    masks = list(product(range(1 << (d-1)), repeat=2))
    queries = tuple(diagnose(d, v) for v in masks)
    p = Poll((1 << len(masks))-1)
    transitions = checks = 0
    for x, y in product(range(1 << d), repeat=2):
        if x <= y:
            continue
        c = Contest(d, 2, (Provider(x), Provider(y)), queries)
        t = Panel(c, (p,)).tape()
        transitions += t.teams*(t.active+1)
        require(transitions <= 50_000_000, "Too many transitions")
        seq = tuple(t.run())
        live = 0
        for i, (u, v) in enumerate(masks, 2):
            want = 1 if not (x >> 1) & u else 2 if not (y >> 1) & v else 3
            require(invoice(seq, i).relay-1 == want, "First failed row")
            if want == 3:
                live |= 1 << i
            checks += 1
        require(seq[-2].left == live, "Silent listener spoke")
    return dict(checked=checks, transitions=transitions)


def dispatch(available, *, backup=True, insist=True, duplicate=False):
    """Eight ordered jobs. Each of eight groups has four acceptable plans.

    Each plan fixes two ranks to exact grades. The other six jobs have to
    be staffed too. Only the four lowest groups have a match on this roster.
    The policy requires four usable groups and, optionally, a reserve.
    """
    keys = tuple(encode(4, 2, g, j) for g in range(1, 5) for j in (3, 2))
    extra = keys[-1] if duplicate else encode(4, 2, 4, 1)
    providers = tuple(map(Provider, keys)) + (Provider(extra, available),)
    questions = []
    polls = []
    for j in range(8):
        for grade in range(4):
            needs = [15]*8
            needs[j] = 1 << (3-(j//2 if j < 4 else j//2-1))
            needs[(j+3) % 8] = 1 << grade
            questions.append(diagnose(6, tuple(m << 1 for m in needs)))
        polls.append(Poll(15 << (4*j), select=3 if insist else 1))
    return Panel(Contest(6, 8, providers, tuple(questions)), tuple(polls), "000011111", backup)


def failed(panel, winners, tape, trace):
    """For one-vote diagnostic programs. No roster enters the date decoder."""
    k = panel.contest.rounds
    n = len(panel.contest.providers)
    answers = tuple(Balance.read(tape, w).relay-1 for w in trace.dates[n:-1])
    for i, (qs, ans) in enumerate(zip(panel.contest.listeners, answers, strict=True)):
        require(sum(p.members >> i & 1 for p in panel.polls) == 1, "Unavailable diagnostic")
        expected = next((j+1 for j, q in enumerate(qs) if j >= len(winners)
                         or not q.test & winners[j]), k+1)
        require(ans == expected, "Incorrect date diagnosis")
    return answers


def ambiguity(active, mode):
    ps = tuple(Provider(x, x in active, prefix=2) for x in (0, 1, 2, 3, 7))
    c = Contest(3, 3, ps, ((Query(0, 0),)*3,))
    return Panel(c, (Poll(1, select=3 if mode == "reserve" else 1),), backup=mode != "seal")


def examples():
    for i, a in enumerate(({0, 1}, {0, 2, 3, 7})):
        for mode in ("seal", "late", "reserve"):
            yield f"ranks-{mode}-{i}", ambiguity(a, mode)
    for i in range(2):
        yield f"dispatch-{i}", dispatch(bool(i))
        yield f"ordinary-{i}", dispatch(bool(i), insist=False)
        yield f"sealed-{i}", dispatch(bool(i), insist=False, backup=False)
    yield "duplicate", dispatch(True, duplicate=True)


def evaluate(name, panel, t, w):
    report = panel.check(t, w)
    if name.startswith("ranks"):
        require(report["ranks"][0] == 2-int(name[-1]), "Wrong prefix rank")
    else:
        report["indices"] = failed(panel, report["winners"], t, w)
        require(report["eligible"].bit_count() == 4 and
                w.answer == int(name.startswith(("ordinary-", "sealed-")) or name == "dispatch-1"),
                "Wrong dispatch")
    return report


def pulses():
    rows = {}
    work = 0
    for name, panel in examples():
        t = panel.tape()
        work += t.teams*t.close
        require(work <= 50_000_000, "Port-tick budget")
        w = simulate(t)
        rows[name] = dict(evaluate(name, panel, t, w), groups=t.teams, slots=t.active,
                          answer=w.answer, dates=w.dates, sample=w.sample, close=t.close,
                          wire=sha256(w.bus).hexdigest())
    for name in ("ordinary", "dispatch", "sealed"):
        a, b = rows[name+"-0"], rows[name+"-1"]
        require(a["winners"] == b["winners"] and a["indices"] == b["indices"] and
                a["dates"][9:] == b["dates"][9:], "A lower offer changed an earlier result")
    return dict(cases=rows, updates=work)


if __name__ == "__main__":
    tasks = (rows, orders, pairs, pulses)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", choices=[f.__name__ for f in tasks])
    name = parser.parse_args().trial
    print(json.dumps(next(f for f in tasks if f.__name__ == name)(), sort_keys=True))
