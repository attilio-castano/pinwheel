"""Compute statistics of groups of collectively covered requirements.

Each local bitmap lists which requirements a single participant can
supply. All participants know the group boundaries. One TX-only word per
participant feeds the two unmodified feedback guards. Decode two BUSY
falls and the end-of-data timestamp, measured in guard ticks.
"""
from itertools import product

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

TEST = ("100", "000")  # absent locally, present locally
START = "100"  # the high symbol arms both guards
FOLD = "011100010011"
REARM = "101000"


def shape(row):
    require(row and all(isinstance(group, str) and set(group) <= {"0", "1"} for group in row),
            "Expected at least one group of binary responses")
    return tuple(map(len, row))


def cost(sizes):
    require(sizes and all(type(x) is int and x >= 0 for x in sizes), "Invalid group lengths")
    g, s = len(sizes), sum(sizes)
    length = 3*s+18*g-3
    budgets = 1+2*s+11*g, 1+s+6*g
    require(max(length, *budgets) <= MAX_BITS, "Outside a single transfer")
    return length, budgets


def encode(row):
    length, _ = cost(shape(row))
    word = START + REARM.join("".join(TEST[int(b)] for b in group)+FOLD for group in row)
    require(len(word) == length, "Incorrect TX length")
    return word


def reference(rows):
    """Independent set union. Never needed by a transmitter or the timing decoder."""
    require(rows and len({shape(r) for r in rows}) == 1, "Different group boundaries")
    answer = []
    for group in zip(*rows, strict=True):
        supplied = {i for skills in group for i, x in enumerate(skills) if x == "1"}
        answer.append(len(supplied) == len(group[0]))
    runs = sum(x and not y for x, y in zip(answer, [False]+answer))
    return sum(answer), runs, int(answer[-1])


def valid(g, count, runs, last):
    return (type(g) is int and g > 0 and last in (0, 1) and 0 <= count <= g and
            int(count > 0) <= runs <= min(count, g-count+last) and last <= runs)


def matches(sizes, result):
    g, s = len(sizes), sum(sizes)
    require(valid(g, *result), "Invalid coverage counts")
    n, r, b = result
    return 2*s+9*g-2+2*n+r-b, s+5*g+n-b


def delays(g, count, runs, last):
    require(valid(g, count, runs, last), "Invalid coverage counts")
    u = g-count
    falls = runs-last
    return 17+12*u-6*falls+6*last, 22+12*u-falls//2+6*last


def latest(g):
    return 22+12*g


def completed(c, e):
    """Count covered runs followed by a gap. No reference clock origin needed."""
    return (2*(e-c-5)+4)//11


def observed(g, origin, c, e):
    """Accept exactly the results consistent with ±1 on each of the three readings."""
    require(all(type(t) is int for t in (origin, c, e)), "Use integer guard ticks")
    h = completed(c, e)
    incomplete, last = divmod((c-origin-17+6*h+2)//6, 2)
    answer = g-incomplete, h+last, last
    x, y = delays(g, *answer)
    epochs = origin, c-x, e-y
    require(max(epochs)-min(epochs) <= 2, "Inconsistent coverage timestamps")
    return answer


def decode(g, c, e):
    result = observed(g, 0, c, e)
    require(delays(g, *result) == (c, e), "Expected exact timestamps")
    return result


def perturbations(g, origin, c, e):
    """All one-tick changes to a recorded triple, leaving the wire timing untouched."""
    for a, b, d in product((-1, 0, 1), repeat=3):
        yield observed(g, origin+a, c+b, e+d)
