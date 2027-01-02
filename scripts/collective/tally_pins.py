"""Private multi-role calendars. Only the two BUSY falls enter Tally.read()."""
from dataclasses import asdict

from streaming_wire_cases import require

from . import overlap_pins, sample_line_pins as pins
from .overlap import Layout
from .tally import Tally, census, expand


def trial(runner, name, layout, rows, lags=None, *, wrong=None, collision=False):
    expected = census(rows)
    g = sum(expected)
    words = tuple(expand(layout.masks, row) for row in rows)
    lags = lags if lags is not None else (0,)*len(rows)
    report = pins.trial(runner, name, words, lags, (4, 8), layout.credits(g), layout.deadline(g))
    if collision:
        require(g == layout.alias, "Only test ambiguity at the predicted boundary")
        answer = None
    else:
        answer = layout.read(g, *report["relative"])
    if wrong is None:
        require(report["hits"] == layout.bills(expected), "Incorrect data charges")
        offsets = [t-p for t, p in zip(report["relative"], layout.stops(expected), strict=True)]
        require(min(offsets) >= 0 and max(offsets) <= max(lags) <= 1, "Unexpected delay")
        require(collision or answer == expected, "Incorrect calendar")
    else:
        require(expected != wrong and answer == wrong, "Missing predicted error")
    report.update(layout=asdict(layout), slots=g, rows=rows, expected=expected, answer=answer)
    return report


def tally_small(runner):
    seq = [trial(runner, "tally-one-"+x, Tally(3, True), (x,))
           for x in ("H", "B", "A", "-")]
    seq.append(trial(runner, "tally-even", Tally(3, False), ("HABA-", "H--B-")))
    seq.append(trial(runner, "tally-odd", Tally(3, True), ("HABA-", "H--B-"), (1, 1)))
    return seq


def tally_controls(runner):
    code = Tally(3, True)
    pair = [trial(runner, f"tally-alias-{j}", code, (row,), collision=True)
            for j, row in enumerate(("AAAAAA-", "HHHHBBB"))]
    pins.paired(*pair)
    require(pair[0]["stops"] == pair[1]["stops"], "Missed predicted alias")
    rows = ("BAA", "B--")
    early = trial(runner, "tally-zero", code, rows)
    edge = trial(runner, "tally-one", code, rows, (0, 1))
    late = trial(runner, "tally-two", code, rows, (0, 2), wrong=(2, 1, 0, 0))
    require(early["relative"] == edge["relative"] == (28, 16) and
            late["relative"] == (20, 16), "Timing control")
    for report in (edge, late):
        require(report["programs"] == early["programs"] and report["packets"] == early["packets"]
                and report["frames"][0] == early["frames"][0] and
                report["frames"][2:] == early["frames"][2:] and
                len(report["frames"][1]) == 3 and
                report["frames"][1][0] == early["frames"][1][0] and
                report["frames"][1][-1] == early["frames"][1][-1] and
                report["frames"][1][1][1] == early["frames"][1][1][1],
                "Expected one moved refill only")
    return [*pair, early, edge, late]


def panel():
    """One member offers the missing A in the final slot."""
    rows = [["-"]*66 for _ in range(16)]
    for j in range(66):
        if j % 4 in (0, 2):
            rows[j//4 % 8][j] = "A"
        if j % 4 in (0, 1):
            rows[8+j//4 % 8][j] = "B"
    first = tuple(map("".join, rows))
    rows[0][-1] = "A"
    return first, tuple(map("".join, rows))


def tally_panel(runner):
    pair = [trial(runner, f"tally-panel-{j}", Tally(9, True), rows, (0, 1)*8)
            for j, rows in enumerate(panel())]
    require(pins.paired(*pair) == 1, "Expected a single different refill")
    return pair


def opposite():
    return (("A"*77+"-"*931, "B"*845+"-"*163),
            ("A"*821+"-"*187, "-"*1008))


def tally_scale(runner):
    pair = [trial(runner, f"tally-scale-{j}", Tally(32, True), rows)
            for j, rows in enumerate(opposite())]
    pins.paired(*pair)
    c, e = pair[0]["relative"]
    require(pair[1]["relative"] == (c+4, e), "Expected only one C credit")
    return pair


def tally_baseline(runner):
    """Short two-line cell. Same private presence bits, with one sender in each pool."""
    cases = []
    for j, rows in enumerate(opposite()):
        a, b = rows
        require(set(a) <= set("A-") and set(b) <= set("B-"), "Check role assignment")
        left = "".join("1" if x == "A" else "0" for x in a)
        right = "".join("1" if x == "B" else "0" for x in b)
        record = overlap_pins.trial(runner, f"tally-baseline-{j}", Layout(23),
                                    (left,), (right,))
        require(record["answer"] == census(rows), "Different calendar semantics")
        cases.append(record)
    overlap_pins.paired(*cases)
    return cases
