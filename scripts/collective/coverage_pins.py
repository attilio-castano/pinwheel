"""Pin replay for a union of skill lists followed by a count of complete shifts."""
from streaming_wire_cases import require

from . import coverage as cv
from .weighted_pins import transfer

SIZES = (3, 5, 4, 6, 3, 7, 4, 5)


def roster(pattern):
    """Three contributors per shift. The first skill has a backup."""
    require(len(pattern) == len(SIZES) and set(pattern) <= {"0", "1"}, "Invalid roster")
    return tuple(tuple("".join("1" if (i % 3 == person or (person == 2 and i == 0))
                               and (complete == "1" or i != size-1) else "0"
                               for i in range(size))
                       for size, complete in zip(SIZES, pattern, strict=True))
                 for person in range(3))


def trial(runner, name, rows, expect, *, change=(0, 0), wrong=None):
    require(cv.reference(rows) == expect, "Unexpected union")
    sizes = cv.shape(rows[0])
    g = len(sizes)
    n, budgets = cv.cost(sizes)
    inputs = tuple(map(cv.encode, rows))
    report = transfer(runner, name, inputs, tuple(x+y for x, y in zip(budgets, change, strict=True)),
                      cv.latest(g))
    require(report["bits"] == n and report["counts"] == cv.matches(sizes, expect),
            "Unexpected duration or charges")
    result = cv.decode(g, *report["delays"])
    if wrong is None:
        require(result == expect and change == (0, 0), "Bad coverage report")
    else:
        require(result == wrong and result != expect, "Missing timing counterexample")
    require(all(answer == result for answer in cv.perturbations(g, report["origin"], *report["stops"])),
            "Lost one-tick tolerance")
    report.update(groups=sizes, rows=rows, expected=expect, change=change, result=result)
    return report


def coverage(runner):
    base = roster("11000111")
    changed = roster("11000110")
    require(sum(i != j for i, j in zip("".join(map("".join, base)), "".join(map("".join, changed)),
                                       strict=True)) == 1, "Expected one changed skill")
    return [
        trial(runner, "coverage-base", base, (5, 2, 1)),
        trial(runner, "coverage-last", changed, (4, 2, 0)),
        trial(runner, "coverage-split", roster("10100111"), (5, 3, 1)),
        trial(runner, "coverage-duplicate", base[::-1]+base[:1], (5, 2, 1)),
        trial(runner, "coverage-all", roster("11111111"), (8, 1, 1)),
        trial(runner, "coverage-none", roster("00000000"), (0, 0, 0)),
        trial(runner, "coverage-vacuous", (("",),), (1, 1, 1)),
        trial(runner, "coverage-gaps", (("000", "0", "010", ""),), (1, 1, 1)),
    ]


def coverage_controls(runner):
    rows = roster("11000111")
    expect = (5, 2, 1)
    return [
        trial(runner, "coverage-credit-c", rows, expect, change=(-1, 0), wrong=(5, 3, 1)),
        trial(runner, "coverage-credit-e", rows, expect, change=(0, 1), wrong=(4, 4, 1)),
    ]
