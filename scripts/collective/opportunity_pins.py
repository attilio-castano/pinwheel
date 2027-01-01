"""Pin-level mixed roles and dispatch. See collective-opportunities.md.

A report records both the receiver's decision and every pair of stop
times. Only the receiver's bit is supplied by RX. Decode the private
receipts from the two guard traces, without changing the host schedule.
"""

from hashlib import sha256

from streaming_wire_cases import require

from .arbitration_pins import paired
from .dispatch import Dispatch
from .duplex_pins import exercise
from .duplex_raw import simulate
from .opportunity_cases import cascade, mixed, small, tie
from .opportunity_trials import broken


def play(runner, name, case, **kw):
    d = isinstance(case, Dispatch)
    tape = (case.program() if d else case).tape()
    raw = simulate(tape, **kw)
    expected = case.check(tape, raw, kw.get("marker_lag", 0))
    report = exercise(runner, "opportunity-"+name, tape, raw, **kw)
    report.update(expected if d else expected._asdict(), wire=sha256(raw.bus).hexdigest())
    return report


def opportunity_small(runner):
    cases = [("mixed", mixed()), ("tie", tie()), *small()]
    return [play(runner, name, case) for name, case in cases]


def opportunity_controls(runner):
    runs = []
    for name, t, u in broken():
        a, b = simulate(t), simulate(u)
        a.check(t)
        b.check(u)
        changed = [i for i, (x, y) in enumerate(zip(a.dates, b.dates, strict=True)) if x != y]
        same = a.bus[:t.period] == b.bus[:u.period]
        if name == "missing-silence":
            require(same and a.answer == b.answer and changed == [1], "Missed private damage")
        elif name == "late-entry":
            require(not same and a.answer != b.answer and changed, "Missed incorrect award")
        else:
            require(same and a.answer != b.answer and not changed, "Missed incorrect policy")
        for i, (tape, raw) in enumerate(((t, a), (u, b))):
            r = exercise(runner, f"opportunity-{name}-{i}", tape, raw)
            r.update(broken=bool(i), same_word=same, changed=changed,
                     correct_bit=a.answer, correct_sample=a.sample)
            runs.append(r)
    runs.append(play(runner, "shift", mixed(), x_delay=1, marker_lag=1, table_lag=1))
    return runs


def opportunity_fleet(runner):
    pair = [play(runner, f"fleet-{i}", cascade(bool(i))) for i in range(2)]
    paired(*pair, 1, 1 << 48)
    a, b = pair
    require(a["hired"] == (*range(1, 8), None) and b["hired"] == tuple(range(8)) and
            a["answer"] == 0 and b["answer"] == 1 and b["sample"] == a["sample"]+4,
            "Wrong chain of assignments")
    require((a["teams"], a["active"], len(a["programs"]), a["wall"]) == (414, 235, 1248, 8443)
            and 400*8*16-3*a["wall_fast"] == 542, "Unexpected three-net price")
    for key, count in (("hired", 8), ("exit", 9), ("dates", 301), ("bills", 301)):
        require(sum(x != y for x, y in zip(a[key], b[key], strict=True)) == count,
                "Unexpected changes to "+key)
    return pair
