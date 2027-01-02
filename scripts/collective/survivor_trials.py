"""Independent specification and score censuses plus larger rank inputs.

Run with PYTHONPATH=scripts python3.12 -B -m collective.survivor_trials five
or replace 'five' by 'scale'. JSON contains counts and replayable witnesses.
"""

import argparse
import json
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, prod, factorial
from random import Random

from streaming_wire_cases import require

from .cancellation import (bound, extension, group, members, remaining, request,
                           singleton, tree)
from .survivor_search import by_code, shortest
from .survivors import decode, encode, order, pack, scores, serial


def _profiles(n):
    """Traverse every labelled triple table, keeping the acyclic ones."""
    tests = tuple(combinations(range(n), 3))
    edges = tuple(combinations(range(n), 2))
    profiles = {}
    for winners in product(*tests):
        ask = dict(zip(tests, winners, strict=True))
        try:
            seq = extension(n, ask)
        except RuntimeError as exc:
            if "cycle" not in str(exc):
                raise
            continue
        counts = Counter(tuple(i for i in t if i != x) for t, x in ask.items())
        digits = tuple(counts[k] for k in edges)
        require(digits not in profiles, "Different rules share a score vector")
        literal = tuple(singleton(*e) for e in seq)
        require(request(n, literal) == ask and scores(n, literal) == digits, "Bad linear extension")
        profiles[digits] = ask
    return profiles


def _vectors(n, profiles):
    """Independent pass over all digits whose sum could be correct."""
    attempts = passed = 0
    count = comb(n, 3)
    for digits in product(range(n-1), repeat=comb(n, 2)):
        if sum(digits) != count:
            continue
        attempts += 1
        try:
            seq = order(n, digits)
        except RuntimeError as exc:
            if not str(exc).startswith(("Stalled", "Overlapping")) or digits in profiles:
                raise
            continue
        passed += 1
        ask = profiles[digits]
        require(request(n, tuple(singleton(*e) for e in seq)) == ask, "Incorrect witness")
        require(request(n, decode(n, pack(n, digits))) == ask, "Incorrect compression")
    require(passed == len(profiles), "Some feasible rule was rejected")
    return attempts


def five():
    n = 5
    profiles = _profiles(n)
    vectors = _vectors(n, profiles)
    indexes = tuple(combinations(range(n), 2))
    renames = [tuple(indexes.index(tuple(sorted((p[i], p[j])))) for i, j in indexes)
               for p in permutations(range(n))]
    unseen = set(profiles)
    classes, totals, failures = Counter(), Counter(), Counter()
    first = None
    budget = 40_000_000
    while unseen:
        digits = min(unseen)
        orbit = {tuple(digits[k] for k in p) for p in renames}
        require(orbit <= unseen, "Orbits overlap or a renaming is missing")
        unseen.difference_update(orbit)
        actual = shortest(n, profiles[digits], cap=budget)
        budget -= actual.attempts
        result = by_code(n, pack(n, digits), cap=budget)
        budget -= result.attempts
        cost = len(result.word)
        require(len(actual.word) == cost, "Two shortest compilers disagree")
        classes[cost] += 1
        totals[cost] += len(orbit)
        for renamed in sorted(orbit):
            value = pack(n, renamed)
            greedy = by_code(n, value, cap=budget, greedy=True)
            budget -= greedy.attempts
            extra = len(greedy.word)-cost
            require(extra >= 0, "Better than exact")
            failures[extra] += 1
            if extra and first is None:
                first = dict(code=value, optimum=cost, greedy=len(greedy.word))
    require(totals[n-1] == 105 and min(totals) == n-1 and max(totals) == bound(n),
            "Extremal predictions")
    return dict(tables=3**comb(n, 3), feasible=len(profiles), vectors=vectors,
                classes=classes, lengths=totals, extra=failures, example=first,
                cuts=40_000_000-budget)


def scale():
    rng = Random(4701)
    report = []
    for n in (4, 8, 16, 32, 64, 128, 256):
        ordering = [rng.sample(range(i+1, n), n-i-1) for i in range(n)]
        word = serial(ordering)
        value = encode(n, word)
        recovered = decode(n, value)
        require(len(recovered) == bound(n), "Wrong worst-case length")
        full = group(n)
        samples = [0, 1, full, full-1] + [rng.getrandbits(n) for _ in range(16)]
        for subset in samples:
            live = set(members(subset))
            for i, row in enumerate(ordering):
                if i in live:
                    partner = next((k for k in row if k in live), None)
                    if partner is not None:
                        live.difference_update((i, partner))
            require(remaining(recovered, subset) == sum(1 << i for i in live), "Wrong owner")
        tree_word = tree(n)
        require(scores(n, decode(n, encode(n, tree_word))) == scores(n, tree_word), "Tree")
        report.append(dict(n=n, lower=(prod(factorial(i) for i in range(n))-1).bit_length(),
                           upper=((n-1)**comb(n, 2)-1).bit_length(), example=value.bit_length(),
                           digits=comb(n, 2), triangles=comb(n, 3), samples=len(samples),
                           compressed=len(recovered), tree=len(tree_word)))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", choices=("five", "scale"))
    name = parser.parse_args().trial
    print(json.dumps((five if name == "five" else scale)(), sort_keys=True))
