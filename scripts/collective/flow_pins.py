"""End-to-end split examples. Only raw words, scripts and taps enter the Lean bank.

In addition to the pin reports, check the whole logical register against a
problem-specific oracle. Failed timing controls must fail for the right reason.
"""
from dataclasses import asdict

from streaming_wire_cases import require

from .arbitration_pins import paired
from .duplex_install import install
from .duplex_pins import exercise
from .duplex_raw import simulate
from .flow_repair import Queue
from .flow_replay import Spec
from .flow_route import handoff
from .flow_tap import events, record


def check(runner, label, program, policy, *, failure=None, actual=None, **kw):
    tape = program.split(policy)
    fixed = install(tape, **kw)
    r = simulate(tape, **kw)
    ref = program.report()
    discrepancy = None
    try:
        program.check(tape, r, policy, kw.get("marker_lag", 0))
    except RuntimeError as exc:
        discrepancy = str(exc)
    require(discrepancy == failure, f"Unexpected result in {label}: {discrepancy}")
    votes = [r.bus[t+4]+2*r.bus[t+6] for t in range(0, tape.period, 12)]
    if actual is not None:
        require(r.answer == actual and votes != list(ref.votes)+[0],
                "Failed to reproduce the damaged wave")
    start = 12*(tape.active-1)
    phases = [next((t-start for t in line if start <= t < start+12), None) for line in r.mute]
    report = exercise(runner, "flow-"+label, tape, r, **kw)
    report.update(failure=failure, expected=int(policy[ref.count]), budget=fixed.budget(),
                  actual_votes=votes, final_phases=phases, intended_register=asdict(ref.finish),
                  drained=[t for t in range(tape.period, tape.clear) if r.bus[t]])
    return report


def flow_drain(runner):
    p = events((1, 0), (1,))
    before, after = [check(runner, name, q, "1") for name, q in
                     (("before", p), ("after", record(p)))]
    for field in ("bus", "hits", "sample", "answer", "wall"):
        require(before[field] == after[field], f"Tap changed {field}")
    require(before["dates"] == after["dates"][:2] and
            after["drained"] == sorted(before["drained"]+[45, 48]), "Missing drain difference")
    return [before, after]


def path(veto):
    return Queue(2, (0,)*7+(veto,), (0,)+tuple(1 << j for j in range(7)))


def flow_repair(runner):
    reports = []
    for separate in (False, True):
        for bit in (0, 1):
            q = path(bit)
            result = q.check(sample=7, separate=separate)
            require(result.count == 1-bit and q.reference()[1] == (85 if bit else 170),
                    "Wrong grant pattern")
            label = ("separate-" if separate else "folded-")+str(bit)
            report = check(runner, label, q.program(sample=7, separate=separate), "01")
            report.update(retry_grant=q.reference(), inputs=asdict(q))
            reports.append(report)
        paired(*reports[-2:], 7, 1 << 62)
    return reports


def flow_controls(runner):
    first, last = [path(i).program(sample=7) for i in range(2)]
    ok = check(runner, "shifted", last, "01", x_delay=1, marker_lag=1, table_lag=1)
    wrong = check(runner, "late", first, "01", y_delay=1, failure="Public slot wave", actual=0)
    hidden = check(runner, "hidden", last, "01", y_delay=1, failure="Public slot wave", actual=0)
    require(wrong["expected"] == 1 and hidden["expected"] == 0 and
            hidden["final_phases"] == wrong["final_phases"] == [None]+[5]*7+[None] and
            hidden["actual_votes"][9:17] == wrong["actual_votes"][9:17] == [1]+[0]*7,
            "Missing alias")
    return [ok, wrong, hidden]


def chain_cases():
    f = (0, 3, 5, 1, 4, 6, 3, 7)
    g = (7, 1, 6, 0, 5, 4, 2, 3)
    for veto, values, bit in ((0, f, 0), (1, f, 0), (1, g, 2)):
        yield Queue(2, (0, 0, veto), (0, 1, 0)), values, bit


def flow_chain(runner):
    reports = []
    for j, (q, v, b) in enumerate(chain_cases()):
        p = handoff(q.program(), (0, 1, 2), v, b)
        retries, grants = q.reference()
        z = p.report()
        require(z.votes[4:7] == tuple(grants >> k & 1 for k in range(3)) and
                z.finish.late == 0 and z.finish.early == 7 ^ v[grants] and
                1-z.count == v[grants] >> b & 1, "Wrong program at the seam")
        report = check(runner, f"chain-{j}", p, "10")
        report.update(retry_grant=(retries, grants), inputs=asdict(q),
                      values=v, sample_bit=b, result=v[grants])
        reports.append(report)
    paired(*reports[:2], 2, 1 << 62)
    a, b = reports[1:]
    require(a["frames"][3:] == b["frames"][3:] and a["budget"] == b["budget"] and
            [[t for t, _ in p] for p in a["frames"]] == [[t for t, _ in p] for p in b["frames"]]
            and [r["answer"] for r in reports] == [1, 0, 1], "Changed public schedules")
    return reports


def table_cases():
    values = (11, 2, 6, 9, 1, 7, 9, 3, 9, 10, 13, 6, 5, 4, 11, 12)
    for fam in ("slice", "duo", "trio", "binary", "clock", "fixed"):
        yield Spec(fam, 4, 3, 10, 2, values)


def flow_tables(runner):
    reports = []
    for spec in table_cases():
        p = spec.build()
        spec.check(p)
        report = check(runner, spec.family, p, spec.policy)
        report.update(inputs=asdict(spec))
        reports.append(report)
    return reports
