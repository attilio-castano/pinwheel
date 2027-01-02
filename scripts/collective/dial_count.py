"""Count exactly which functions different observers can distinguish.

Run with PYTHONPATH=scripts python3.12 -B -m collective.dial_count
The bit at 64*b+a represents the two private masks a, b.
"""
from collections import Counter
from itertools import product

from streaming_wire_cases import require

from . import dial
from .showcase import BOOK


ALL = (1 << 4096)-1


def rules(bus):
    def choices(j):
        yield None
        for i in dial.readable(bus, j):
            yield dial.avoid(i)
            yield dial.needs(i)
    return product(*(choices(j) for j in range(6)))


def packed(bus, offset):
    """Bit planes, including every possible input to the other bank."""
    loads = [sum(1 << i for i in range(4096) if i >> (j+offset) & 1) for j in range(6)]
    grants = set()
    choices = set()
    for code in rules(bus):
        result = []
        for j, t in enumerate(code):
            gate = ALL if t is None else loads[t.job] if t.missing else ~result[t.job]
            result.append(loads[j] & gate)
        # Independent greedy evaluator for every local input. The other
        # bank never enters a bit operation, even at the same job index.
        for data in range(64):
            scalar = dial.jobs(code, data).schedule()[0]
            require(all((plane >> (data << offset) ^ scalar >> i) & 1 == 0
                        for i, plane in enumerate(result)), "Incorrect bit plane")
        choices.add(tuple(dial.advance(bus, j, t) for j, t in enumerate(code)))
        grants.add(tuple(result))
    require(len(choices) == len(grants), "Some distinct timings have identical grants")
    return grants


def first(a, b):
    remaining = ALL
    misses = []
    for x, y in zip(a, b, strict=True):
        kept = remaining & (x | y)
        misses.append(remaining ^ kept)
        remaining = kept
    return *misses, remaining


def counts():
    a, b = packed(dial.A, 0), packed(dial.B, 6)
    require((len(a), len(b)) == (15, 10395), "Missing programs")
    indices = [next((i for i in range(3) if x >> i & 1), 3) for x in BOOK.eligible]
    # Intern equal columns by exact equality to share their storage.
    # Hashes are used only by the underlying Python dictionaries.
    pool = {}

    def intern(v):
        return pool.setdefault(v, len(pool))

    jobs, crews, answers, parity = Counter(), Counter(), Counter(), Counter()
    for x in a:
        for y in b:
            miss = first(x, y)
            jobs[tuple(map(intern, miss))] += 1
            parity[intern(miss[1] | miss[3] | miss[5])] += 1
            turns = [0]*4
            for u, row in zip(indices, miss, strict=True):
                turns[u] |= row
            crews[tuple(map(intern, turns))] += 1
            answers[intern(turns[1])] += 1
    require(len(jobs) == len(crews) == len(parity) == 149981 and len(answers) == 147463,
            "Unexpected observational classes")
    for name, table in (("job", jobs), ("crew", crews), ("answer", answers), ("parity", parity)):
        print(name, len(table), "largest class", max(table.values()))
    print("Distinct columns", len(pool))


if __name__ == "__main__":
    counts()
