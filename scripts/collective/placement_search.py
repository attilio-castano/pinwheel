"""Direct finite checks of changing-coordinate programs. No synthesis in the oracle."""
from itertools import combinations, product
import json

from streaming_wire_cases import require

from . import holds, placements as pl
from .cut_search import subsets
from .front_search import profiles


def starts(k, h):
    for x in range(k):
        for others in combinations(range(x+1, x+k), h-1):
            yield (x,)+others


def identity(wheel, src, stop):
    """All reachable placements through stop inclusive. No merging allowed."""
    k, h = wheel.k, len(src)
    states = {src}
    masks = tuple(subsets(wheel.waits))
    for n in range(stop+1):
        require(len(states) < 2_000_000, "Search budget")
        yield n, states
        if n == stop:
            return
        after = (tuple(y+int(y % k not in day) for y in before)
                 for before in states for day in masks)
        states = {row for row in after if len({x % k for x in row}) == h}


def joint(block, catalog, *, pairs):
    fixed, slots = block.layout
    k = block.wheel.k
    table = {}
    for f in catalog:
        if not pl.allowed(f, block.cap):
            continue
        denied = block.emit(f)
        require(all(row <= set(block.wheel.waits) for row in denied), "Invalid wait")
        panel = holds.replay(k, denied)
        require(tuple(holds.value(panel, x) for x in block.src) ==
                tuple(block.dst[i] for i in f), "Wrong action")
        table[f] = sum(1 << (t*k+p) for t, row in enumerate(denied) for p in row)
    require(block.emit(block.cap) == fixed and len(slots) ==
            (table[tuple(range(len(block.cap)))] ^ table[block.cap]).bit_count(),
            "Wrong number of comparisons")
    if pairs:
        for a, b in product(table, repeat=2):
            combined = tuple(map(min, a, b))
            require(table[combined] == (table[a] | table[b]), "Wrong joint action")
    return len(table), len(table)**2 if pairs else 0


def survey(wheel, h, stop):
    k = wheel.k
    catalog = tuple(profiles(h, h-1))
    base = tuple(range(h))
    checks = boundaries = thresholds = single = pairs = 0
    for src in starts(k, h):
        # A negative translation exercises the seam.
        src = pl.shift(src, -k)
        first = {}
        nearest = {}
        path = pl.forced(wheel, src, stop)
        for n, states in identity(wheel, src, stop):
            low = next(path)
            require(low in states and all(all(x <= y for x, y in zip(low, state))
                                          for state in states), "Incorrect minimum motion")
            # Check rejected endpoints too.
            for dst in combinations(range(src[0], src[0]+n+k), h):
                if dst[-1]-dst[0] >= k:
                    continue
                a, b = pl.lengths(wheel, src, dst, base)
                require((a <= n and (b is None or n <= b)) == (dst in states),
                        "Incorrect identity interval")
                checks += 1
            for dst in sorted(states):
                for cap in catalog:
                    if any(dst[j] > src[i]+n for i, j in enumerate(cap)):
                        continue
                    first.setdefault(cap, n)
                    key = cap, pl.shift(dst, -(dst[0]//k)*k)
                    nearest.setdefault(key, (n, dst[0]//k))
        if h < k or len(wheel.waits) == h:
            for cap in catalog:
                size = pl.first(wheel, src, cap)
                require((size if size <= stop else None) == first.get(cap), "Wrong duration")
                dst = list(pl.forced(wheel, src, size))[-1]
                block = pl.Block(wheel, src, dst, cap, size)
                thresholds += len(block.layout[1])
                a, b = joint(block, catalog, pairs=k <= 5)
                single += a
                pairs += b
                for out in starts(k, h):
                    n, turns = pl.nearest(wheel, src, out, cap)
                    require(((n, turns) if n <= stop else None) == nearest.get((cap, out)),
                            "Wrong turn or duration")
                    known = pl.shift(out, turns*k)
                    lo, hi = pl.lengths(wheel, src, known, cap)
                    require(n == lo and (hi is None or n <= hi), "Unattainable duration")
                    boundaries += 1
        else:
            require(first == {base: 0}, "Full wheel admitted a positive delay")
    return checks, boundaries, thresholds, single, pairs


def main():
    for k in range(2, 8):
        wheels = subsets(range(k)) if k < 6 else [tuple(range(0, k, 2))]
        rows = [survey(holds.Wheel(k, tuple(sorted(w))), h, k+1)
                for w in wheels if w for h in range(2, k+1)]
        a, b, c, d, e = map(sum, zip(*rows))
        print(json.dumps(dict(width=k, intervals=a, endpoints=b, slots=c, profiles=d, pairs=e)),
              flush=True)


if __name__ == "__main__":
    main()
