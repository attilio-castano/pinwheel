"""One leg of a tripartite graph per owner. All edges are row-major.

Position (i,j,k) in the literal encoding tests A[i,j], B[j,k], C[k,i].
The parity encoding uses a cyclic basis of the 2 by 2 matrix product
over the field with two elements. Each owner computes the same four
XORs and rotates the last three positions according to its role.
"""
from itertools import product
from math import isqrt

from streaming_wire_cases import require


def size(x):
    n = isqrt(len(x))
    require(n >= 1 and len(x) == n*n and set(x) <= set("01"), "Expected a square bitmap")
    return n


def count(graph):
    """Independent oracle. Intersect an outgoing row with an incoming column."""
    a, b, c = graph
    n = size(a)
    require(size(b) == size(c) == n, "Nonconformable legs")
    rows = [int(b[i:i+n], 2) for i in range(0, n*n, n)]
    cols = [int(c[i::n], 2) for i in range(n)]
    return sum((rows[j] & cols[i]).bit_count()
               for i, j in product(range(n), repeat=2) if a[n*i+j] == "1")


def literal(x, role):
    n = size(x)
    require(role in (0, 1, 2), "No such leg")
    return "".join(x[n*p[role]+p[(role+1) % 3]] for p in product(range(n), repeat=3))


def xor(a, b):
    return "".join("0" if x == y else "1" for x, y in zip(a, b, strict=True))


def split(x, n):
    m = n//2
    return tuple("".join(x[i*n+j:i*n+j+m] for i in range(start, start+m))
                 for start in (0, m) for j in (0, m))


def cyclic(x, role):
    n = size(x)
    require(role in (0, 1, 2) and n & (n-1) == 0, "Expected a binary subdivision")

    def encode(y, side):
        if side == 1:
            return y
        a, b, c, d = split(y, side)
        u, v = xor(b, d), xor(c, d)
        w = xor(b, v)
        rest = (b, c, xor(a, w))
        groups = (a, u, v, w) + rest[role:] + rest[:role]
        return "".join(encode(q, side//2) for q in groups)

    return encode(x, n)


def costs(depth):
    """Per participant. Charge a bitwise XOR once per combined edge."""
    require(depth >= 0, "Negative depth")
    return dict(edges=4**depth, direct=8**depth, parity=7**depth,
                xors=4*(7**depth-4**depth)//3)


def orbit():
    """Generate the changes of basis from the ordinary seven products.

    Matrix masks have entries with weights 1, 2, 4 and 8 in row-major order.
    A linear form selects entries by the same bit weights. This search is
    over basis changes only. No completeness assumption is needed.
    """
    def mul(a, b):
        return sum(sum((a >> (2*i+t)) & (b >> (2*t+j)) & 1 for t in range(2)) % 2 << (2*i+j)
                   for i, j in product(range(2), repeat=2))

    inverses = {a: b for a, b in product(range(16), repeat=2) if mul(a, b) == 9}

    def change(p, q, form):
        return sum(((mul(mul(inverses[p], 1 << i), q) & form).bit_count() % 2) << i
                   for i in range(4))

    ordinary = ((9, 12, 1, 8, 3, 5, 10), (9, 1, 10, 5, 8, 3, 12), (9, 10, 12, 3, 5, 8, 1))
    result = set()
    for p, q, r in product(inverses, repeat=3):
        terms = [tuple(change(s, t, x) for x in forms) for s, t, forms in
                 zip((p, q, r), (q, r, p), ordinary, strict=True)]
        result.add(tuple(sorted(zip(*terms, strict=True))))
    return result
