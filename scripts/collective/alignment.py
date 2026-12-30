"""Ordered matches, the pin algorithm and what can be recovered from its replies.

Rows and rises are binary strings, in chronological order. A row group
consists of one or more suppliers. The matrix is the OR within each group.
The empty row/column cases in the mathematics have no physical transfer.
"""
from itertools import accumulate

from streaming_wire_cases import require

from .programs import binary, bits


def shape(rows):
    require(rows and all(isinstance(r, str) and len(r) == len(rows[0]) and bits(r)
                         for r in rows), "Invalid matrix")
    return len(rows), len(rows[0])


def union(groups):
    require(groups and all(groups), "Empty supplier group")
    shape(tuple(row for group in groups for row in group))
    return tuple(binary("1" in c for c in zip(*g, strict=True)) for g in groups)


def equality(left, right):
    """A longest ordered matching here is a longest common subsequence."""
    require(left and right, "Empty string")
    return tuple(binary(x == y for y in right) for x in left)


def optimum(rows):
    """Conventional scalar dynamic program, including the empty borders."""
    _, n = shape(rows)
    table = [(0,)*(n+1)]
    for row in rows:
        prev, curr = table[-1], [0]
        for j, b in enumerate(row):
            curr.append(max(curr[-1], prev[j+1], prev[j]+int(b)))
        table.append(tuple(curr))
    return tuple(table)


def stream(rows):
    """One phase per row, one bit on each link."""
    _, n = shape(rows)
    d = (False,)*n
    result = []
    for row in rows:
        a, out = True, []
        for b, v in zip(bits(row), d, strict=True):
            out.append(a and (v or b))
            a = v or (a and not b)
        result.append(binary(out))
        d = out
    return tuple(result)


def scores(rises):
    """All optimum values from the received bits alone."""
    _, n = shape(rises)
    return ((0,)*(n+1),) + tuple(tuple(accumulate(map(int, r), initial=0)) for r in rises)


def choices(rises):
    """Exact Boolean interval of all matrices with these replies.

    d and u are neighboring vertical signals. If a=0, the previous
    horizontal gap is one, so u must be zero. If a=1 and d=1,
    u must be one. Either way b is free. Only (a,d)=(1,0)
    distinguishes the two values of b. Here b=u.
    """
    _, n = shape(rises)
    d, patterns = "0"*n, []
    for row in rises:
        a, pattern = True, []
        for v, u in zip(bits(d), bits(row), strict=True):
            if a and not v:
                pattern.append(str(int(u)))
            else:
                require(u == a, "Inconsistent vertical signals")
                pattern.append("*")
            # a + v = a' + u
            a = v or (a and not u)
        patterns.append("".join(pattern))
        d = row
    return tuple(patterns)


def supports(rises):
    """Smallest set of offers that preserves every prefix answer at once."""
    return tuple(p.replace("*", "0") for p in choices(rises))


def trace(rises):
    """Recover one simultaneous witness using only neighboring signals.

    From a validated transcript, scan back to the last rise within the
    available columns. If it was also a rise above, pass that cutoff up.
    Otherwise the corner is forced and we consume the column. No score
    arithmetic or access to the offers is needed.
    """
    m, j = shape(rises)
    pairs = []
    for i in reversed(range(m)):
        k = rises[i].rfind("1", 0, j)
        if k < 0:
            break
        if i and rises[i-1][k] == "1":
            j = k+1
        else:
            pairs.append((i, k))
            j = k
    return tuple(reversed(pairs))
