"""Run one bounded trial with python -m collective.opportunity_trials MODE.

Use PYTHONPATH=scripts from the repository root. The projection comparison
requires the built DispatchLayout module. Keep its compiler independent of
the pin replay, which starts at actual TX frames.
"""

import argparse
import json
import os
import subprocess
from dataclasses import asdict, replace
from hashlib import sha256
from itertools import product

from streaming_wire_cases import require

from .dispatch import Dispatch
from .duplex_raw import simulate
from .opportunities import IDLE, Bid, Need, Program, Round, decode
from .opportunity_cases import cascade, demo, fleet_names, mixed, small, tie
from .standing_trials import invoice
from .summons import best, price, shortest


def slot_check(program):
    tape = program.tape()
    expected = program.oracle()
    slots = tuple(tape.run())
    require(tuple(s.answer for s in slots) == tuple(program.votes(expected.winners)), "Slot word")
    require(tape.total(slots) == tape.active-program.questions+expected.count, "Wrong count")
    actual = tuple(invoice(slots, i) for i in range(tape.teams))
    require(actual == expected.bills and tuple(map(decode, actual)) == expected.exit, "Balance")
    return expected


def roles(d=2):
    """All two-row tapes with a cover, two anonymous actors and independent loads."""
    options = (IDLE,)+tuple(Bid(x) for x in range((1 << d)-1))
    options += tuple(Need(m) for m in range(1 << (d-1)))
    entries = tuple(Round(d, (IDLE, i, j), True) for i, j in product(options, repeat=2))
    visits = probes = runs = 0
    exits = set()
    for b in product((False, True), repeat=2):
        for xs in product(entries, repeat=2):
            p = Program((True,)+b, xs, "010")
            e = slot_check(p)
            probes += e.count
            visits += len(p.enabled)*(p.slots+1)
            runs += 1
            exits.add(e.exit[1:])
    return dict(runs=runs, port_steps=visits, probes=probes, exits=len(exits))


def queues(n=3):
    """Every binary score matrix and request with two jobs, including prebooking."""
    runs = checks = 0
    counts = [0, 0, 0]
    for values in product(range(2), repeat=2*n):
        scores = tuple(zip(values[::2], values[1::2], strict=True))
        for enabled in product((False, True), repeat=n):
            for rates in product((None, 0, 1, 2), repeat=2):
                for select in product((False, True), repeat=2):
                    policy = "010"[:sum(select)+1]
                    d = Dispatch(1, scores, rates, (), enabled, select, policy)
                    p = d.program()
                    report = d.compare(slot_check(p))
                    runs += 1
                    checks += len(p.enabled)*(p.slots+1)
                    counts[report["count"]] += 1
    return dict(runs=runs, port_steps=checks, counts=counts)


def isolation():
    """Check all names both before and after introducing an additional permission."""
    _, names = fleet_names()
    runs = comparisons = 0
    for extra in (False, True):
        d = cascade(extra)
        for j, name in enumerate(names):
            signals = tuple(1 << (v-1) if v else 0 for v in name)
            accepted = [i for i in range(len(names)) if all(
                g.tests[i] is None or g.tests[i] & signal
                for g, signal in zip(d.gates, signals, strict=True))]
            require(accepted == [j], "Alias damaged singleton access")
            comparisons += len(d.gates)*len(names)
            runs += 1
    return dict(runs=runs, comparisons=comparisons)


def all_widths(k):
    """Independent enumeration modulo row order for budgets up to k."""
    def extend(prefix, low, budget):
        yield prefix
        for u in range(low, budget-1):
            yield from extend(prefix+(u,), u, budget-u-2)
    return extend((), 1, k)


def layers(k=32):
    """Compare balanced layers to every integer partition using the same rank count."""
    from .summons import counts
    checked = 0
    for widths in all_widths(k):
        slots = sum(widths)+2*len(widths)
        sizes = counts(widths)
        require(max(sizes) <= best(slots).capacity and
                sizes[-1] <= best(slots, False).capacity, "Unequal group improves capacity")
        checked += 1
    return dict(partitions=checked, frontier=[
        (i, best(i).capacity, best(i, False).capacity) for i in range(k+1)])


def search():
    """Minimize replay edges for each constraint, holding the three-wire test fixed."""
    seen = passed = 0
    winners = {}
    for n in range(1, 513):
        a = shortest(n)
        for m in range(2, 33):
            for s in range(1, 65):
                seen += 1
                x = price(n, m, s, a)
                if x["margin"] <= 0:
                    continue
                passed += 1
                for key, match in (("all", True), ("wide", s >= 32),
                                   ("byte", s <= 8), ("main", m >= 8 and s <= 16),
                                   ("long", m >= 16 and s <= 16)):
                    if match and (key not in winners or x["edges"] < winners[key]["edges"]):
                        winners[key] = x
    a = shortest(400)
    require(a == fleet_names()[0], "Unexpected 400-vehicle alphabet")
    return dict(seen=seen, passed=passed, winners=winners, target=price(400, 8, 16, a),
                required_rows=price(400, 8, 16, shortest(400, False)))


def edited(a, b):
    """Fast TX positions per site, indexed from zero."""
    return [(i, j) for i in range(a.teams)
            for j, (x, y) in enumerate(zip(a.private(i), b.private(i), strict=True)) if x != y]


def replay_cases():
    yield from small()
    for i in range(2):
        yield f"fleet-{i}", cascade(bool(i))


def pulses():
    summaries = {}
    budget = 0
    for name, example in [("mixed", mixed()), ("tie", tie()), *replay_cases()]:
        dispatch = isinstance(example, Dispatch)
        p = example.program() if dispatch else example
        tape = p.tape()
        budget += tape.teams*tape.close
        require(budget <= 50_000_000, "Raw pulse budget")
        tr = simulate(tape)
        report = example.check(tape, tr)
        row = dict(active=tape.active, ports=tape.teams, close=tape.close, sample=tr.sample,
                   digest=sha256(tr.bus).hexdigest(), answer=tr.answer, dates=tr.dates)
        row.update(report if dispatch else report._asdict())
        summaries[name] = row
    a, b = (summaries[f"fleet-{i}"] for i in range(2))
    x, y = (cascade(bool(i)).program().tape() for i in range(2))
    require(edited(x, y) == [(1, 15)] and (x.table, x.select, x.marker, x.strobe) ==
            (y.table, y.select, y.marker, y.strobe), "Wrong private edit")
    require(a["hired"] == (*range(1, 8), None) and b["hired"] == tuple(range(8)) and
            a["answer"] == 0 and b["answer"] == 1 and b["sample"] == a["sample"]+4,
            "Wrong award cascade")
    return dict(port_ticks=budget, sessions=summaries)


def broken():
    t = mixed().tape()
    # Remove the first zero silence of the first (winning) bidder.
    # A is already provided by the permanent cover.
    a = list(t.actions)
    a[2] = replace(a[2], a=a[2].a | 2)
    yield "missing-silence", t, replace(t, actions=tuple(a))
    # At the first test, let the failed listener return in the second contest.
    a = list(t.actions)
    a[3] = replace(a[3], d=a[3].d & ~(1 << 3))
    yield "late-entry", t, replace(t, actions=tuple(a))
    # Move a public sample from the last bit of job 3 to its retirement.
    t = demo().program().tape()
    select = list(t.select)
    select[-2], select[-1] = 0, 2
    yield "wrong-contact", t, replace(t, select=tuple(select))


def faults():
    out = {}
    for name, a, b in broken():
        u, v = simulate(a), simulate(b)
        u.check(a)
        v.check(b)
        changed = [i for i, (x, y) in enumerate(zip(u.dates, v.dates, strict=True)) if x != y]
        public = u.bus[:a.period] == v.bus[:b.period]
        if name == "missing-silence":
            require(public and u.answer == v.answer and changed == [1], "Missed local fault")
        elif name == "late-entry":
            require(not public and u.answer != v.answer and changed, "Missed re-entry")
        else:
            require(public and u.answer != v.answer and not changed, "Missed readout error")
        out[name] = dict(public_same=public, changed=changed, samples=(u.sample, v.sample),
                         answers=(u.answer, v.answer))
    return out


def soundings():
    """Compare machine words generated from the same external inputs in Lean and Python."""
    cases = list(replay_cases())
    data = json.dumps([asdict(d) for _, d in cases])
    command = ["lake", "--no-cache", "env", "lean", "--run", "scripts/CollectiveDispatch.lean"]
    result = subprocess.run(command, env=dict(os.environ, LEAN_NUM_THREADS="1"), input=data,
                            text=True, capture_output=True)
    require(result.returncode == 0, result.stdout[-1200:] + result.stderr[-1200:])
    checks = {}
    for (name, d), line in zip(cases, result.stdout.splitlines(), strict=True):
        z = json.loads(line)
        t = d.program().tape()
        for i, row in enumerate(z["sites"]):
            expected = [((a.a >> i & 1) + 2*(a.b >> i & 1) + 4*(a.d >> i & 1) +
                         8*(a.e >> i & 1) + 16*a.keep) for a in t.actions]
            require(row == expected, f"{name} wrong projection at site {i}")
        require(len(z["sites"]) == t.teams and tuple(z["select"]) == t.select and
                tuple(z["policy"]) == tuple(c == "1" for c in t.table), "Controller disagreement")
        checks[name] = dict(fields=t.teams*t.active, controls=t.active,
                            digest=sha256(line.encode()).hexdigest())
    return checks


if __name__ == "__main__":
    tests = (roles, queues, isolation, layers, search, pulses, faults, soundings)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=[f.__name__ for f in tests])
    mode = parser.parse_args().mode
    print(json.dumps(next(f for f in tests if f.__name__ == mode)(), sort_keys=True))
