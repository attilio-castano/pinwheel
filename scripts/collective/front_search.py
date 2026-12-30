"""Small simultaneous timetables compared to direct play of all enabled subsets."""
from itertools import combinations_with_replacement, product
import json
from math import comb

from streaming_wire_cases import require

from . import fronts, holds
from .cut_search import subsets


def profiles(h, bound):
    for f in combinations_with_replacement(range(h), h):
        if all(i <= y <= i+bound for i, y in enumerate(f)):
            yield f


def optimum(wheel, h, bound, b):
    """Exact first identity by playing all subsets.

    Keep the number of waits at each start. Once two starts have
    merged modulo k, no suffix can separate their final phases.
    A wait beyond the target cannot be undone. No other pruning.
    """
    k = wheel.k
    frontier = {(0,)*h}
    seen = set()
    finish = (bound,)*h
    t = 0
    while finish not in frontier:
        key = t % k, frozenset(frontier)
        if key in seen:
            return None
        seen.add(key)
        after = set()
        for used in frontier:
            positions = tuple((b+i+t-w) % k for i, w in enumerate(used))
            if len(set(positions)) < h:
                continue
            movable = [i for i, p in enumerate(positions) if used[i] < bound and p in wheel.waits]
            for wait in subsets(movable):
                after.add(tuple(w+int(i in wait) for i, w in enumerate(used)))
        require(len(after) < 2_000_000, "Search budget")
        frontier = after
        t += 1
    return t


def replay(frame, f):
    word = frame.emit(f)
    end = holds.replay(frame.wheel.k, word)
    got = tuple(holds.value(end, frame.base+i)-frame.end for i in range(frame.h))
    require(f == got, "Wrong arrival profile")
    packed = sum(1 << (t*frame.wheel.k+p) for t, row in enumerate(word) for p in row)
    require(packed.bit_count() == sum(frame.bound+i-y for i, y in enumerate(f)), "Wrong hold count")
    return packed


def survey(k, all_profiles=True):
    trials = rejected = replayed = pairs = 0
    for h in range(2, k+1):
        for bound in range(1, h):
            catalog = tuple(profiles(h, bound))
            if bound == h-1:
                require(len(catalog) == comb(2*h, h)//(h+1), "Incomplete catalog")
            for waits in subsets(range(k)):
                if not waits:
                    continue
                wheel = holds.Wheel(k, tuple(sorted(waits)))
                for b in range(k):
                    trials += 1
                    length = optimum(wheel, h, bound, b)
                    if h == k and len(waits) < h:
                        require(length is None, "Unexpected full-width identity")
                        rejected += 1
                        continue
                    frame = fronts.Frame(wheel, h, bound, b)
                    require(length == frame.size, "Not the optimum")
                    if not all_profiles:
                        continue
                    table = {f: replay(frame, f) for f in catalog}
                    replayed += len(table)
                    require(len(set(table.values())) == len(catalog), "Collapsed profiles")
                    span = table[catalog[0]] ^ table[catalog[-1]]
                    require(span.bit_count() == bound*h-bound*(bound+1)//2, "Variable slot count")
                    if k <= 5:
                        for a, c in product(catalog, repeat=2):
                            require(table[tuple(map(min, a, c))] == table[a] | table[c],
                                    "Joint resolution failed")
                        pairs += len(table)**2
    return dict(k=k, trials=trials, rejected=rejected, replayed=replayed, pairs=pairs)


def main():
    for k in range(2, 8):
        print(json.dumps(survey(k, k <= 6)), flush=True)


if __name__ == "__main__":
    main()
