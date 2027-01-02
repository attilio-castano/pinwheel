"""Exhaustive checks of the question compiler. Run as collective.query_search."""
from fractions import Fraction
from itertools import product
import json
from math import comb

from streaming_wire_cases import require
from . import queries as q


def direct(table):
    """Independent sensitivity test over all edges of every restricted cube."""
    active = {}
    for s in range(len(table)):
        active[s] = sum(i for i in q.bits(s) if any(
            not p & ~s and table[p] != table[p ^ i] for p in range(len(table))))
    return active


def charge(n, family, m):
    result = 0
    for s, labels in family:
        r = s.bit_count()
        result += (Fraction(2, n*(n+1)) if r == 1 else
                   Fraction(1+m*labels.bit_count(), (1+m*r)*comb(n, r)))
    return result


def all_questions(n):
    seen = set()
    for table in product((False, True), repeat=1 << n):
        family = q.analyze(table)
        active = direct(table)
        require(all(q.covered(family, s) == active[s] for s in active), "Wrong retained rows")
        require(all(table[s] == table[keep] for s, keep in active.items()), "Dropped value")
        seen.add(family)
    return seen


def exhaustive(n):
    found = all_questions(n)
    samples = ((2, 1), (3, 2), (8, 2))
    maxima = {p: [0, 0] for p in samples}
    winners = {p: [0, 0] for p in samples}
    valid = 0
    for flags in product((False, True), repeat=(1 << n)-1):
        support = [s for s, yes in enumerate(flags, 1) if yes]
        family = q.basis(support)
        if len(family) < len(support):
            continue
        valid += 1
        require(family in found and q.analyze(q.realize(n, family)) == family, "Missing question")
        found.remove(family)
        for m in (1, 2):
            require(charge(n, family, m) <= 1, "Nested-family bound")
        for pair in samples:
            price = q.prices(family, *pair)
            for j, cost in enumerate((price.binary, price.timed)):
                if cost > maxima[pair][j]:
                    maxima[pair][j] = cost
                    winners[pair][j] = 0
                winners[pair][j] += int(cost == maxima[pair][j])
    require(not found, "Extra question")
    for k, m in samples:
        target, _ = q.threshold(n, k, m, q.hardest(n, k))
        require([target.binary, target.timed] == maxima[k, m], "Not maximal")
    return dict(n=n, questions=1 << (1 << n), candidates=1 << ((1 << n)-1), distinct=valid,
                widths=[dict(k=p[0], m=p[1], costs=maxima[p], families=winners[p]) for p in samples])


def report(n, k, m):
    quota = q.hardest(n, k)
    price, serial = q.threshold(n, k, m, quota)
    return dict(n=n, k=k, m=m, quota=quota, serial=serial, both=serial+1,
                binary=str(price.binary), timed=str(price.timed),
                binary_bits=price.binary.bit_length(), timed_bits=price.timed.bit_length(),
                decoded=[price.decoded_binary, price.decoded_timed])


if __name__ == "__main__":
    for rows in range(1, 5):
        print(json.dumps(exhaustive(rows), sort_keys=True), flush=True)
    for columns in (8, 12):
        print(json.dumps(report(512, columns, 2), sort_keys=True))
