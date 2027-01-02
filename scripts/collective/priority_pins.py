"""Compare tied field schedules with a fixed-length election plus separate data."""
from streaming_wire_cases import require

from .arbitration_pins import exercise, paired
from .inhibition import live, resolve
from .inhibition_raw import simulate
from .priority import Book, outcome


def run(runner, name, book, entries, *, wrong=False, listen=True):
    if wrong:
        tape = book.tape(entries, compare_fields=True)
        trial, = simulate(tape)
    else:
        tape, trial = book.guard(entries)
    report = exercise(runner, "priority-"+name, tape, trial, listen=listen)
    public = report["captured"] if listen else report["decisions"]
    require(public[-1] == "0", "Final blank")
    decoded = book.decode(int(public[:-1], 2))
    require((decoded != outcome(entries)) == wrong, "Unexpected reconstructed answer")
    kept = live(resolve(tape)[0][-2].phase)
    report.update(widths=book.fields, separate=book.separate, entries=entries,
                  decoded=decoded, intended=outcome(entries), eligible=kept, wrong=wrong)
    return report


def priority_small(runner):
    book = Book((0, 1, 0))
    cases = (((0, 0),), ((0, 0), (1, 0)), ((1, 0), (1, 1)), ((1, 1), (2, 0)))
    return [run(runner, f"middle-{i}", book, entries) for i, entries in enumerate(cases)]


def priority_control(runner):
    book = Book((0,)*15+(4,))
    entries = ((15, 5), (15, 10), (7, 0))
    a = run(runner, "tie", book, entries)
    b = run(runner, "priority-only", book, entries, wrong=True)
    require((a["decoded"], b["decoded"]) == ((15, 15), (15, 10)) and
            (a["eligible"], b["eligible"]) == (3, 2), "Lost tie control")
    return [a, b]


def priority_edit(runner):
    # Vary one low flag, keeping both maximum priorities, every request time and both
    # private completion dates unchanged. Export only the parity of the public word.
    book = Book((0,)*15+(4,))
    a, b = (run(runner, f"low-{x}", book, ((1, 0), (15, x), (15, 10), (3, 0)),
                listen=False) for x in (4, 5))
    paired(a, b, 1, 1 << (63-12))
    require(a["stops"][:12] == b["stops"][:12] and a["sample"] == b["sample"]+4,
            "Private clocks or shared count")
    require(a["answer"] == 0 and b["answer"] == 1, "Policy")
    return [a, b]


def priority_compare(runner):
    widths = (0,)*15+(4,)
    rows = ((15, 5), (15, 10), (7, 0), (14, 0))
    trials = []
    for i, entries in enumerate((rows, ((1, 0), (9, 0), (8, 0), (14, 0)))):
        pair = [run(runner, f"compare-{i}-{j}", Book(widths, bool(j)), entries)
                for j in range(2)]
        a, b = pair
        require(a["decoded"] == b["decoded"] and a["programs"] == b["programs"] and
                a["active"]+3 == b["active"], "Workload or device mismatch")
        trials.extend(pair)
    return trials
