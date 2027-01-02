"""Shared wire trials for the language demonstrations.

Use the normal split installation and exact raw-clock checks. A changed
program is distinct from a damaged delivery of the correct program.
"""
from dataclasses import replace

from streaming_wire_cases import require

from .arbitration_pins import paired
from .flow import Program
from .flow_examples import Interaction, delay, large, repair_cases, twice
from .flow_pins import check


def execute(runner, label, task, **kw):
    p = task.build()
    task.check(p)
    report = check(runner, label, p, task.policy, **kw)
    report.update(inputs=task.request(), decisions=task.decisions()[2])
    return report


def timing_cells(runner):
    out = []
    for wait in (0, 64):
        cases = [delay(b, wait) for b in (0, 1)]
        prefixes = [Program(2, q.build().slots[:-3]).report() for q in cases]
        require(prefixes[0] == prefixes[1], "Premature distinction")
        a, b = [execute(runner, f"timing-{wait}-{q.bit}", q) for q in cases]
        paired(a, b, 0, 1 << 60)
        require(a["actual_votes"][:-2] == b["actual_votes"][:-2] and
                a["actual_votes"][-2:] == [0, 0] and b["actual_votes"][-2:] == [1, 0] and
                a["answer"] == 0 and b["answer"] == 1 and b["sample"] == a["sample"]+4,
                "Timing bit lost")
        out.extend([a, b])
    out.append(execute(runner, "timing-four",
                       Interaction("capture", 4, wait=3, phases=(0, 4, 5, 7))))
    return out


def appointments(runner):
    a, b = [execute(runner, f"twice-{i}", twice(i)) for i in (0, 1)]
    paired(a, b, 0, 1 << 38)
    require(a["decisions"] == ((5, 0, 1), (1, 0, 1)) and
            b["decisions"] == ((5, 1, 4), (4, 1, 4)), "Lost the first appointment")
    c, d = [execute(runner, f"appointment-{i}", q)
            for i, q in enumerate(s for s in repair_cases() if s.family == "appointment")]
    paired(c, d, 2, 1 << 62)
    require(c["decisions"] == ((6, 0, 2),) and d["decisions"] == ((5, 1, 0),)
            and [r["answer"] for r in (a, b, c, d)] == [1, 0, 1, 0], "Appointment mismatch")
    return [a, b, c, d]


def omit(task, i):
    p = task.build()
    slots = list(p.slots)
    slots[i] = replace(slots[i], a=None)
    return Program(p.sites, tuple(slots))


def appointment_controls(runner):
    good = execute(runner, "shift-date", twice(1), x_delay=1, marker_lag=2, table_lag=1)
    late, hidden = [execute(runner, f"shift-veto-{i}", twice(i), y_delay=1,
                            failure="Public slot wave", actual=0) for i in (0, 1)]
    require([r["expected"] for r in (good, late, hidden)] == [0, 1, 0] and
            late["final_phases"] == hidden["final_phases"] == [5]*8+[4],
            "Missing incorrect decision or hidden damage")
    small = execute(runner, "shift-memory", delay(0, 0), y_delay=1, failure="Detector credits")
    require(small["actual_votes"] == small["votes"] and small["answer"] == small["expected"] == 0
            and small["final_phases"] == [None, 5], "Publicly invisible error changed")
    out = [good, late, hidden, small]
    for label, q, k in (("missing-clock", delay(1, 64), 4), ("missing-echo", twice(1), 14)):
        changed = omit(q, k)
        r = check(runner, label, changed, q.policy)
        holds, answer, _ = q.decisions()
        require(r["answer"] != answer and changed.report().finish != holds, "Missing pulse had no effect")
        r.update(omitted=k, nominal_answer=answer, inputs=q.request())
        out.append(r)
    return out


def calendar_matrix(runner):
    a, b = [execute(runner, f"calendar-{i}", large(i)) for i in (0, 1)]
    paired(a, b, 24, 1 << 46)
    require(a["decisions"] == ((0x01010101, 255, 0x00010001),) and
            b["decisions"] == ((0x01010101, 256, 0x01000100),), "Wrong assignment")
    require(a["answer"] == 1 and b["answer"] == 0 and b["sample"] == a["sample"]+4 and
            a["active"] == 283 and a["wall"] == 9787 and 3*a["wall_fast"] < 256*256,
            "Feasibility or public budget changed")
    return [a, b]
