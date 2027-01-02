"""Count the distinguishable private subgraphs of a layered routing problem.

Every edge occurs independently. Both terminals are implicit, with all
vertices in the first and last layers allowed. The empty union counts.
"""
from functools import cache
from itertools import pairwise, product
from math import comb

from streaming_wire_cases import require


@cache
def covers(a, b):
    """a × b Boolean matrices without an empty row or column."""
    require(a > 0 and b > 0, "Empty support")
    return sum((-1)**i*comb(a, i)*((1 << (a-i))-1)**b for i in range(a+1))


def number(widths):
    require(len(widths) > 1 and all(type(x) is int and x > 0 for x in widths), "Invalid widths")
    # Nonempty unions. Keep only the cardinality of the current active set.
    ways = [0]+[comb(widths[0], i) for i in range(1, widths[0]+1)]
    for q in widths[1:]:
        ways = [0]+[comb(q, j)*sum(w*covers(i, j) for i, w in enumerate(ways) if w)
                    for j in range(1, q+1)]
    return 1+sum(ways)


def bits(widths):
    return (number(widths)-1).bit_length()


def paths(widths):
    """One bit per edge, independent of the counting recurrence."""
    result = []
    for path in product(*(range(w) for w in widths)):
        mask = cursor = 0
        for (u, v), (p, q) in zip(pairwise(path), pairwise(widths), strict=True):
            mask |= 1 << (cursor+u*q+v)
            cursor += p*q
        result.append(mask)
    return result


def coefficients(widths):
    """Check GF(2) coefficients and equivalent inputs by complete truth table."""
    size = sum(p*q for p, q in pairwise(widths))
    require(0 < size <= 19, "Enumeration budget")
    universe = paths(widths)
    values = bytearray(1 << size)
    kept = 0
    for mask in range(1 << size):
        union = 0
        for x in universe:
            if x & mask == x:
                union |= x
        # Bit 0 codes no path, bit 1 marks a union of paths.
        values[mask] = (not union) | ((union == mask) << 1)
        kept += union == mask
    require(kept == number(widths), "Disagree on path unions")
    for i in range(size):
        bit = 1 << i
        for mask in range(1 << size):
            if mask & bit:
                values[mask] ^= values[mask ^ bit] & 1
    require(set(values) <= {0, 3}, "Wrong monomial")
    return len(values), kept


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            top = row.bit_length()
            if top not in pivots:
                pivots[top] = row
                break
            row ^= pivots[top]
    return len(pivots)


def columns(widths):
    """Direct ranks on the two-owner communication matrix."""
    size = sum(p*q for p, q in pairwise(widths))
    require(0 < size <= 10, "Matrix budget")
    universe = paths(widths)
    answers = [any(x & m == x for x in universe) for m in range(1 << size)]
    rows = [sum(int(answers[a & b]) << b for b in range(len(answers))) for a in range(len(answers))]
    no = [(1 << len(rows))-1 ^ row for row in rows]
    count = number(widths)
    require(rank(rows) == count-1 and len(set(rows)) == rank(no) == count, "Wrong rank")
    return count


if __name__ == "__main__":
    for shape in ((2, 1, 2), (3, 2, 2), (2, 2, 2), (1, 2, 2, 1),
                  (2, 3, 2), (3, 3, 3), (2, 2, 2, 2, 2), (2, 3, 2, 3)):
        n, c = coefficients(shape)
        print(shape, "inputs", n, "unions", c, "rank", columns(shape) if n <= 1024 else "-")
    for p, d in ((5, 2), (5, 10), (15, 15), (16, 20), (24, 8), (30, 8), (32, 8)):
        shape = tuple(p+j % 2 for j in range(d+1))
        print(p, p+1, d, "bits", bits(shape), "out of", p*(p+1)*d)
