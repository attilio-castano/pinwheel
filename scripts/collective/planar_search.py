"""Compare the disjoint-run test and greedy compiler with all switch settings."""
from collections import Counter
from itertools import combinations, product
import json
from random import Random

from streaming_wire_cases import require
from . import holds, placements as pl, planar
from .front_search import profiles


def images(k, src, rows):
    states = {src}
    for day in rows:
        patterns = tuple(product(*((0, 1) if x == "?" else (int(x),) for x in day)))
        states = {tuple(x+pattern[x % k] for x in state) for state in states for pattern in patterns}
        require(len(states) < 2_000_000, "Search budget")
    return states


def covers(problem, states, stats):
    """Check every increasing partial assignment. Ordered distinct ends
    exclude a merge, so a realizing word also supplies disjoint paths.
    """
    h = problem.h
    for n in range(1, h+1):
        for src in combinations(range(h), n):
            ends = {tuple(row[i] for i in src) for row in states}
            for targets in combinations(range(h), n):
                if all(i <= j <= problem.cap[i] for i, j in zip(src, targets)):
                    stats["partial"] += 1
                    if tuple(problem.dst[j] for j in targets) not in ends:
                        return False
    return True


def brute(problem, catalog, stats):
    """All ways to put thresholds, holds and advances in the free slots."""
    cells = [(i, j) for i in range(problem.h) for j in range(i+1, problem.cap[i]+1)]
    free = [(t, x) for t, mask in enumerate(problem.rows) for x, c in enumerate(mask) if c == "?"]
    all_closed = {(t, x) for t, mask in enumerate(problem.rows) for x, c in enumerate(mask)
                  if c == "0"}
    least = None
    for gates in product([None, (0, 0)]+cells, repeat=len(free)):
        stats["encoders"] += 1
        for f in catalog:
            closed = all_closed | {s for s, g in zip(free, gates) if g is None or f[g[0]] < g[1]}
            row = problem.src
            for t in range(problem.n):
                row = tuple(y+int((t, y % problem.k) not in closed) for y in row)
            if row != tuple(problem.dst[j] for j in f):
                break
        else:
            price = sum(g in cells for g in gates)
            least = price if least is None else min(price, least)
    return least


def check(problem, catalog, stats, states=None, *, exhaustive=False):
    if states is None:
        states = images(problem.k, problem.src, problem.rows)
    stats["families"] += 1
    need = [f for f in catalog if all(x <= y for x, y in zip(f, problem.cap))]
    ok = all(tuple(problem.dst[y] for y in f) in states for f in need)
    if exhaustive:
        require(ok == covers(problem, states, stats), "Mismatch for partial assignment")
        if problem.k*problem.n <= 6:
            low = brute(problem, need, stats)
            require(low == (sum(problem.cap)-sum(range(problem.h)) if ok else None),
                    "Threshold search disagreed")
    require(ok == (problem.obstruction() is None), f"Run test {problem}")
    if not ok:
        stats["impossible"] += 1
        try:
            problem.compile()
        except RuntimeError as error:
            require(str(error).startswith("No "), "Unexpected compilation error")
        else:
            raise RuntimeError("Compiler accepted an impossible mask")
        return
    code = problem.compile()
    stats["programs"] += 1
    stats["variable"] += len(code.slots)
    table = {}
    for f in need:
        word = code.emit(f)
        require(all(mask[x] in ("?", str(int(x not in closed)))
                    for mask, closed in zip(problem.rows, word, strict=True)
                    for x in range(problem.k)), "Changed a fixed instruction")
        end = holds.replay(problem.k, word)
        require(tuple(holds.value(end, x) for x in problem.src) ==
                tuple(problem.dst[j] for j in f), "Incorrect route")
        table[f] = sum(1 << (t*problem.k+x) for t, row in enumerate(word) for x in row)
    stats["profiles"] += len(table)
    if len(table) <= 20:
        for f, g in product(table, repeat=2):
            require((table[f] | table[g]) == table[tuple(map(min, f, g))], "Not a joint code")
        stats["pairs"] += len(table)**2


def sweep(k, src, n, phases=None):
    stats = Counter()
    h = len(src)
    catalog = tuple(profiles(h, h-1))
    alphabet = ["01?" if phases is None or x in phases else "1" for x in range(k)]
    masks = tuple(map("".join, product(*alphabet)))
    for rows in product(masks, repeat=n):
        stats["masks"] += 1
        states = images(k, src, rows)
        stats["settings"] += 2**sum(row.count("?") for row in rows)
        if not any(len({x % k for x in p}) == h for p in states):
            stats["no_identity"] += 1
        for dst in states:
            if len({x % k for x in dst}) != h:
                continue
            for cap in catalog:
                check(planar.Problem(k, src, dst, cap, rows), catalog, stats, states, exhaustive=True)
    return dict(stats)


def varied(seed, count):
    rng = Random(seed)
    stats = Counter()
    for _ in range(count):
        h = rng.randrange(2, 7)
        k = rng.randrange(h, 2*h+2)
        src = tuple(sorted(rng.sample(range(k), h)))
        n = rng.randrange(1, 2*k)
        dst = pl.shift(tuple(sorted(rng.sample(range(k), h))), rng.randrange(0, n+1))
        cap = tuple(sorted(rng.randrange(i, h) for i in range(h)))
        weights = (1, 1, rng.randrange(1, 6))
        rows = tuple("".join(rng.choices("01?", weights=weights, k=k)) for _ in range(n))
        problem = planar.Problem(k, src, dst, cap, rows)
        # Keep this direct oracle small even when the endpoints are impossible.
        if sum(row.count("?") for row in rows) > 18:
            stats["skipped"] += 1
            continue
        check(problem, profiles(h, h-1), stats)
    return dict(stats)


def main():
    for args in [(2, (0, 1), 2), (3, (0, 1, 2), 2),
                 (3, (0, 1), 3), (3, (0, 2), 3), (3, (0, 1, 2), 3),
                 (4, (0, 1, 3), 2), (5, (0, 2, 4), 3, (0, 2, 4))]:
        print(json.dumps(dict(args=args, **sweep(*args))), flush=True)
    print(json.dumps(dict(seed=1313, **varied(1313, 3000))), flush=True)


if __name__ == "__main__":
    main()
