"""Reproduce complete-layout counts and exact repair budgets."""
from itertools import combinations
import json
from math import comb
from random import Random

from streaming_wire_cases import require
from . import cut_count, cut_margin, cut_network


def complete(k, path, disabled):
    # Use only the relative order of the physical cuts, with one per
    # synthetic date. This also works when two non-neighbors commute.
    live = [s.cut for s in path if s not in disabled]
    available = [{(t+r) % k} for t, r in enumerate(live)]
    return cut_network.analyze(k, 0, available).missing is None


def polygon(k, losses, exhaustive):
    ds = cut_margin.diagonals(k, losses)
    total = rejected = 0
    sizes = range(len(ds)+1) if exhaustive else (losses+1,)
    for j in sizes:
        for subset in combinations(ds, j):
            disabled = set(subset)
            witness = cut_margin.forbidden([ds[s] for s in disabled], losses)
            works = complete(k, ds, disabled)
            require((witness is None) == works, "Polygon and layout disagree")
            total += 1
            rejected += not works
    return dict(k=k, losses=losses, exhaustive=exhaustive, subsets=total, rejected=rejected)


def repairs(k, maximum):
    cases = 0
    for losses in range(maximum+1):
        n = cut_margin.duration(k, losses)
        for dates in (n-1, n):
            for b in range(k):
                path = cut_margin.calendar(k, b, dates)
                spare = cut_margin.reserve(k, path)
                block = cut_margin.obstruction(k, path)
                require(spare == len(block)-1, "Reserve disagrees with minimum obstruction")
                require(not complete(k, path, set(block)), "Not an obstruction")
                if dates < n:
                    require(spare < losses, "Shorter origin")
                elif b == 0:
                    require(spare == losses, "Wrong minimum length")
                cases += 1
    return cases


def count(k):
    path = cut_count.passes(k, k-1)
    counts = cut_count.histogram(k, path)
    m = k*(k-1)//2
    d = (k-1)*(k-2)//2
    expect = {m+i: comb(d, i)*2**(d-i) for i in range(d+1)}
    require(counts == expect, "Layout coefficients")
    for n in range(k-2, k+3):
        w = tuple(1+j%3 for j in range(n))
        ans = cut_count.full(k, w)
        if n == k-1:
            require(ans == cut_count.shortest(k, w), "Failed factorization")
        require(ans == cut_count.transfer(k, cut_count.passes(k, n), w), "Failed determinant")
    return dict(k=k, complete=sum(counts.values()), minimal=counts[m])


def irregular(seed, tests):
    """Small independent minimum by direct subset rejection."""
    rng = Random(seed)
    for _ in range(tests):
        k = rng.choice((3, 4, 5))
        n = rng.randint(k-1, k+1)
        rows = [{i for i in range(k) if rng.randrange(4)} for _ in range(n)]
        path = tuple(cut_margin.slots(k, 0, rows))
        block = cut_margin.obstruction(k, path)
        require(not complete(k, path, set(block)), "Wrong certificate")
        require(all(complete(k, path, set(group)) for j in range(len(block))
                    for group in combinations(path, j)), "Shorter loss set")


def main():
    for k in range(2, 9):
        print(json.dumps(count(k)), flush=True)
    for k, q in ((3, 1), (3, 2), (5, 1), (5, 2), (7, 1), (7, 2), (9, 1)):
        print(json.dumps(polygon(k, q, k <= 5)), flush=True)
    cases = sum(repairs(k, k+1) for k in range(3, 16, 2))
    irregular(52012, 200)
    print(json.dumps(dict(calendar_checks=cases, irregular=200)))


if __name__ == "__main__":
    main()
