"""Exhaustive checks on small booking compilers.

Run from the root with PYTHONPATH=scripts python3 -m collective.booking_search.
The direct breadth-first part works with all phases, without quotienting
by whole turns or using the compiler.
"""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
import json
from math import comb

from streaming_wire_cases import require
from .booking_maps import Summary, push, summarize


def normalized(k):
    for first in range(k):
        for more in combinations_with_replacement(range(first, first+k+1), k-1):
            yield Summary((first,)+more)


def direct(k, depth):
    """Compare the exact (unreduced) maps at every length to the formula."""
    m = (k+1)//2
    # A day is encoded here as the set of positions held.
    commands = [{2*i for i in range(m) if word >> i & 1} for word in range(1 << m)]
    layer = {tuple(range(k))}
    sizes = []
    for n in range(depth+1):
        predicted = set()
        for normal in normalized(k):
            f = normal
            while f(0) <= n:
                if f.allows(n):
                    require(summarize(tuple(f.compile(n)), m) == f, "Compiler disagreement")
                    predicted.add(f.values)
                f = f.shift(1)
        require(layer == predicted, f"Bad calendar set at k={k} length={n}")
        sizes.append(len(layer))
        if n < depth:
            layer = {tuple(y+int(y % k not in held) for y in x)
                     for x in layer for held in commands}
    return sizes


def survey(k):
    """Check the two interval ends against repeated forced motion."""
    m = (k+1)//2

    @cache
    def slowest(cuts, dates):
        if dates == 0:
            return tuple(range(k))
        return push(cuts, slowest(cuts, dates-1))

    def fits(f, n):
        return n >= 0 and all(lo <= x <= j+n for j, (lo, x) in
                             enumerate(zip(slowest(f.cuts, n), f.values, strict=True)))

    needs_turn = 0
    exceptions = Counter()
    counts = Counter()
    maxima = Counter()
    for f in normalized(k):
        r = f.rank
        counts[r] += 1
        n = f.distance
        needs_turn += int(not f.allows(n))
        short = f.shortest()
        maxima[r] = max(maxima[r], short.distance)
        require(short.normal() == f and short.allows(short.distance), "No short representative")
        for b in (0, 1):
            g = f.shift(b)
            lower, upper = g.lengths()
            for length in (lower-1, lower, lower+1):
                require(fits(g, length) == g.allows(length), "Lower bound")
            if upper is not None:
                for length in (upper-1, upper, upper+1):
                    require(fits(g, length) == g.allows(length), "Upper bound")
            if b:
                require(g.allows(lower), "One extra turn did not suffice")
                require((upper is None) == (r <= m), "Wrong threshold rank")
            if r > m:
                next_max = g.shift(r-m).lengths()[1]
                if next_max != upper+r*(k-m):
                    require(lower < k, "Translation outside transient")
                    if g.allows(lower):
                        exceptions[r] += 1
    require(sum(counts.values()) == k*comb(2*k-1, k-1), "Lift count")
    require(max(maxima.values()) == 2*k-1, "Worst shortest length")
    entries = slowest.cache_info().currsize
    slowest.cache_clear()
    return dict(phases=k, maps=sum(counts.values()), by_rank=counts, longest_shortest=maxima,
                extra_turn=needs_turn, transient_exceptions=exceptions, forced_rows=entries)


def main():
    for k, depth in ((3, 20), (5, 20), (7, 13), (9, 0)):
        result = survey(k)
        if depth:
            result["direct"] = direct(k, depth)
        print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
