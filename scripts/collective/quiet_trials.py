"""Exercise successful and broken joins with one shared set of pin trials."""

from streaming_transport import Opcode
from streaming_wire_cases import require

from . import bank, quiet as q, quiet_pins as pins
from .flow_date_demos import paired
from .showcase import BOOK, Directory


def cases():
    changed = Directory(3, (3, 0, 6, 7, 5, 2, 0))
    yield "before", (49, 62, 2), BOOK, 2
    yield "after", (53, 62, 2), BOOK, 2
    yield "heard", (53, 62, 2), changed, 2
    yield "different", (53, 62, 1), changed, 2
    yield "last", (63, 63, 8), BOOK, 2
    yield "alternate", (63, 63, 5), Directory(3, (1, 1, 1, 1, 1, 1, 0)), 2
    yield "early", (0, 0, 15), BOOK, 0
    yield "mixed", (1, 0, 9), BOOK, lambda i, p, j: (i+2*p+j) % 3
    yield "late-blocker", (49, 62, 2), BOOK, q.late_blocker
    yield "late-grant", (1, 0, 1), BOOK, lambda *tap: 3 if tap == (0, 0, q.GAP) else 0
    yield "late-question", (0, 0, 1), BOOK, lambda *tap: 3 if tap == (q.QUESTION, 0, q.RX) else 0
    yield "late-release", (63, 63, 8), BOOK, lambda *tap: 3 if tap == (q.CLOCK, 1, q.CREW+2) else 2


def check(name, row):
    # Keep separate witnesses for a grant error, a selection error, a
    # wrong bit with the right selection, and a correct bit with a timeout.
    changed = (row["grants"] != row["expected_grants"], row["observed"] != row["choices"],
               row["answer"] != row["expected"], row["faults"])
    weak = {
        "late-blocker": (True, True, True, ()),
        "late-grant": (False, True, True, ()),
        "late-question": (False, False, True, ()),
        "late-release": (False, False, False, (19,)),
    }
    require(row["certified"] == (name not in weak), "Wrong delay class")
    require(changed == weak.get(name, (False, False, False, ())), f"Unexpected outcome {name}")


def quiet_repair(runner):
    reports = []
    for name, masks, book, lag in cases():
        net = q.install(*masks, book, lag=lag)
        traces, replies, report = bank.execute(runner, "quiet-"+name, net.images, net.wires,
                                               net.plans, net.length, joined=True)
        row = pins.inspect(net, traces, *masks, book)
        check(name, row)
        require(report["edges"] == row["cost"]["edges"] and report["reference_sha256"] == row["trace"],
                "Trace ordering mismatch")
        require(not any(r.fault for log in replies for r in log), "Unexpected fault in host reply")
        frames = [[(t, r.packet) for t, r, _ in plan.frames] for plan in net.plans]
        shifts = [(t.chip, t.pin, j, t.delay) for j, pair in enumerate(net.wires)
                  for line in pair for t in line]
        report.update(rx_port=q.RX, periods=net.periods, frames=frames, shifts=shifts, **row.pop("cost"))
        report.update(row)
        reports.append(report)
    paired(*reports[:2], Opcode.START, 1 << 96, owner=2)
    return reports
