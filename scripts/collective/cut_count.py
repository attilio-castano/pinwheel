"""Counts of programmable layouts. The input weights are per-slot odds.

In date t, retaining a given slot has weight weights[t], omitting it
has weight 1. Setting every weight to 1 counts all feasible masks.
"""
from collections import Counter, defaultdict
from itertools import combinations, groupby
from math import comb, prod

from streaming_wire_cases import require
from .cut_margin import slots


def passes(k, n):
    return tuple(slots(k, 0, [range(k)]*n))


def transfer(k, path, weight):
    """Accumulate weighted masks by sorting permutation."""
    states = {tuple(range(k)): 1}
    for s in path:
        r = s.cut
        nxt = defaultdict(int)
        for labels, count in states.items():
            after = list(labels)
            if labels[r-1] < labels[r]:
                after[r-1], after[r] = after[r], after[r-1]
            nxt[labels] += count
            nxt[tuple(after)] += count*weight[s.date]
        states = nxt
    return states.get(tuple(reversed(range(k))), 0)


def histogram(k, path):
    """Keep one coefficient per number of retained slots."""
    states = {tuple(range(k)): Counter({0: 1})}
    for s in path:
        r = s.cut
        nxt = defaultdict(Counter)
        for labels, coeff in states.items():
            after = list(labels)
            if labels[r-1] < labels[r]:
                after[r-1], after[r] = after[r], after[r-1]
            nxt[labels].update(coeff)
            nxt[tuple(after)].update({j+1: v for j, v in coeff.items()})
        states = nxt
    return dict(sorted(states.get(tuple(reversed(range(k))), {}).items()))


def shortest(k, weights):
    """All k-1 logical cuts permitted on each of k-1 dates."""
    require(len(weights) == k-1, "Wrong number of weights")
    return prod(weights)*prod(a+b+a*b for a, b in combinations(weights, 2))


def determinant(rows):
    """Fraction-free elimination on an integer matrix."""
    n = len(rows)
    sign = previous = 1
    for i in range(n-1):
        pivot = next((j for j in range(i, n) if rows[j][i]), None)
        if pivot is None:
            return 0
        if i != pivot:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            sign *= -1
        a = rows[i][i]
        for j in range(i+1, n):
            for t in range(i+1, n):
                value = a*rows[j][t]-rows[j][i]*rows[i][t]
                rows[j][t], rem = divmod(value, previous)
                require(rem == 0, "Non-integral pivot")
        previous = a
    return sign*rows[-1][-1]


def full(k, weights):
    """Arbitrary number of dates, all cuts available. Use divided derivatives
    at repeated weights. Both determinants have the same row orientation.
    """
    require(type(k) is int and k >= 2 and all(type(t) is int for t in weights),
            "Use integer slot weights")
    n = len(weights)
    if n < k-1:
        return 0
    shape, plain = [], []
    for x, group in groupby(sorted(weights)):
        for r, _ in enumerate(group):
            # Coefficient of t^r in (x+t)^a (1+x+t)^b.
            def term(a, b):
                return sum(comb(a, l)*comb(b, r-l)*x**(a-l)*(1+x)**(b-r+l)
                           for l in range(max(0, r-b), min(a, r)+1))

            shape.append([term(max(0, k-j)+n-j, j-1) for j in range(1, n+1)])
            plain.append([term(n-j, 0) for j in range(1, n+1)])
    result, rem = divmod(determinant(shape), determinant(plain))
    require(rem == 0, "Non-integral count")
    return result
