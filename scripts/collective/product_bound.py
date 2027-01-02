"""Can six ANDs communicate a binary 2 by 2 product to one listener?

Search just the supports for the six invertible inputs on each side.
The remaining nine nonzero inputs on either side are singular. Give
them every candidate mask which meets two necessary conditions.
If even those masks project to fewer than nine distinct observations
at some invertible input of the other party, no labeling is possible.

Run without arguments for the full check, or --reduce for a fast
check using column permutations and exchanging transposed factors.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations, product
import json

MASKS = tuple(x for x in range(64) if x.bit_count() >= 4)
INVERTIBLE = (6, 7, 9, 11, 13, 14)
SINGULAR = tuple(x for x in range(1, 16) if x not in INVERTIBLE)


def mul(x, y):
    return sum(sum((x >> (2*i+k)) & (y >> (2*k+j)) & 1 for k in (0, 1)) % 2 << (2*i+j)
               for i, j in product((0, 1), repeat=2))


def verify_algebra():
    """Check all the properties of the multiplication used by the search."""
    def expect(ok):
        if not ok:
            raise RuntimeError("Incorrect matrix classification")
    for g in INVERTIBLE:
        for op in (lambda x: mul(g, x), lambda x: mul(x, g)):
            expect(len(set(map(op, range(16)))) == 16)
            expect(set(map(op, INVERTIBLE)) == set(INVERTIBLE))
            expect(set(map(op, SINGULAR)) == set(SINGULAR))
    expect(len(SINGULAR) == 9)
    for x in SINGULAR:
        expect(max(Counter(mul(x, y) for y in INVERTIBLE).values()) == 2)
        expect(max(Counter(mul(y, x) for y in INVERTIBLE).values()) == 2)


def families(reduce):
    if not reduce:
        yield from combinations(MASKS, 6)
        return
    # At least one side uses a four-bit mask, or both sides are handled
    # by the last line. Put such a mask at 001111. Keep one representative
    # under permutations inside and outside it. Numeric ordering is arbitrary.
    maps = [[sum(1 << p[i] for i in range(6) if (x >> i) & 1) for x in range(64)]
            for p in permutations(range(6)) if set(p[:4]) == set(range(4))]
    for more in combinations(MASKS[1:], 5):
        f = (15,)+more
        if not any(tuple(sorted(a[x] for x in f)) < f for a in maps):
            yield f
    yield from combinations((x for x in MASKS if x.bit_count() > 4), 6)


def separates(f, m):
    return len({x & m for x in f}) == 6


def partners(f):
    """Enumerate all second families retaining injectivity in both directions."""
    choices = [m for m in MASKS if separates(f, m)]
    # Two second masks must be distinguishable at every first mask.
    def extend(remaining, chosen):
        if len(chosen) == 6:
            yield chosen
            return
        for i, x in enumerate(remaining):
            if len(remaining)-i+len(chosen) < 6:
                break
            yield from extend([y for y in remaining[i+1:] if (x, y) in allowed], chosen+(x,))
    if len(choices) >= 6:
        allowed = {(x, y) for x, y in combinations(choices, 2) if all((x ^ y) & z for z in f)}
        yield from extend(choices, ())


def capacity(g, reserved):
    """Most distinct candidate observations available at the worst projection."""
    options = []
    for x in range(64):
        obs = tuple(x & y for y in g)
        if reserved.isdisjoint(obs) and max(Counter(obs).values()) <= 2:
            options.append(obs)
    return min((len(set(column)) for column in zip(*options, strict=True)), default=0)


def search(reduce=False):
    verify_algebra()
    rows, pairs, left, both = 0, 0, 0, 0
    best = 0
    for f in families(reduce):
        rows += 1
        for g in partners(f):
            pairs += 1
            reserved = {a & b for a in f for b in g}
            room = capacity(g, reserved)
            if room >= 9:
                left += 1
            if room > best or room >= 9:
                room = min(room, capacity(f, reserved))
                best = max(best, room)
                if room >= 9:
                    both += 1
    if both or (not reduce and rows != 74613) or pairs == 0:
        raise RuntimeError(("Unresolved", rows, pairs, left, both))
    return dict(reduced=reduce, first=rows, pairs=pairs, nine_left=left, nine_both=both,
                best_minimum=best)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--reduce", action="store_true")
    print(json.dumps(search(parser.parse_args().reduce), sort_keys=True))
