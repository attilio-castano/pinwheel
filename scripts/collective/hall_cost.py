"""How much of two reverse dates can an earlier group actually read?

The real supply remaining at the cut is fixed and known. One message
must let any compatible prefix recover its own two membership vectors.
"""
from streaming_wire_cases import require

from .hall import indices, interval, members, returns


def tests(n, x):
    zeros = interval(0, n) ^ x
    return zeros, x & (zeros << 1)


def signature(n, x, pair):
    """Only remembered comparisons, encoded as two subsets of slots."""
    lo, hi = pair
    require(0 <= lo <= hi <= n, "Unordered return dates")
    z, y = tests(n, x)
    return z & interval(n-lo, n), y & interval(n-hi, n)


def count(n, x):
    z, y = tests(n, x)
    return 1+y.bit_count()+sum(1+(y & interval(0, i)).bit_count() for i in indices(z))


def maximum(n):
    """Integral maximum over the number of 01 transitions."""
    b = (n+1)//3
    return (2*n+5)**2//24, sum(2 << (2*i) for i in range(b))


def realize(n, x, pair):
    """Two rows, deadline n, total H+2 for H<n independent of the signature.

    Make the first row short. The second either consumes exactly its
    opportunities or is an empty row, contributing no earlier release.
    """
    l, u = signature(n, x, pair)
    if x == interval(0, n):
        return ((n, n, 1), (n, n, 1))
    a = next(indices(l), n)
    b = next(indices(u), n)
    if b < a:
        second = (x & interval(b, a)).bit_count()
    else:
        b, second = n, 1
    return ((a, n, x.bit_count()+2-second), (b, n, second))


def probe(n, x, pair, other):
    """One common prefix fed by a supplier chosen to leave exactly x."""
    l, u = signature(n, x, pair)
    m, v = signature(n, x, other)
    if l ^ m:
        t = next(indices(l ^ m))
        return x | (1 << t), (t, t+1, 1)
    require(u ^ v, "Indistinguishable dates")
    t = next(indices(u ^ v))
    return x | (1 << (t-1)), (t-1, t+1, 1)


def distinguish(n, x, p, q):
    """Recompute both *complete* schedules, including the common prefix."""
    supply, job = probe(n, x, p, q)

    def result(pair):
        jobs = (job,) + realize(n, x, pair)
        dates = returns(n, supply, jobs)
        require(signature(n, x, dates[1]) == signature(n, x, pair), "Wrong suffix")
        return tuple(m & 1 for m in members(n, jobs, dates))

    require(result(p) != result(q), "Prefix did not distinguish")
