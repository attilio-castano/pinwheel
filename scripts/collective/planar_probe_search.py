"""Check the diagnostic tests against switch play, including minimality."""
from collections import Counter
from itertools import product
import json

from streaming_wire_cases import require
from . import planar, planar_probes as pr, planar_search as direct
from .front_search import profiles


def library(problem):
    """One independently found witness per reachable output vector."""
    states = {problem.src: ()}
    for mask in problem.rows:
        options = tuple(frozenset(x for x, c in enumerate(day) if c == "0")
                        for day in product(*("01" if c == "?" else c for c in mask)))
        states = {tuple(x+int(x % problem.k not in stop) for x in row): word+(stop,)
                  for row, word in states.items() for stop in options}
        require(len(states) < 2_000_000, "Search budget")
    return states


def image(problem, f):
    return tuple(problem.dst[j] for j in f)


def menu(cap):
    return tuple(f for f in profiles(len(cap), len(cap)-1)
                 if all(x <= y for x, y in zip(f, cap)))


def certificates(h):
    """Isolate every run for every legal cap, with exact image sets."""
    counts = Counter()
    oracle = {}
    for cap in profiles(h, h-1):
        tests = pr.shifts(cap)
        require(pr.gap(cap, tests) is None, "Incomplete shifts")
        counts["caps"] += 1
        counts["tests"] += len(tests)
        catalog = menu(cap)
        for run in pr.obligations(cap):
            counts["obligations"] += 1
            logical = pr.isolate(cap, run, even=False)
            physical = pr.isolate(cap, run)
            if run not in oracle:
                labels = direct.images(h, logical.src, logical.rows)
                points = direct.images(physical.k, physical.src, physical.rows)
                lifted = {tuple(physical.dst[j-1] for j in row) for row in labels}
                require(min(min(row) for row in labels) > 0 and lifted == points,
                        "Expansion changed the action")
                oracle[run] = points
            states = oracle[run]
            for f in catalog:
                hit = image(physical, f) in states
                require(hit != pr.covers(f, run), "Wrong obstruction")
                counts["profiles"] += 1
                counts["excluded"] += int(not hit)
            require(physical.obstruction() is not None, "Missing counterexample")
        for i in range(len(tests)):
            require(pr.gap(cap, tests[:i]+tests[i+1:]) is not None, "Redundant test")
    return dict(layouts=len(oracle), **counts)


def black_box(h):
    """All ternary masks at fixed endpoints, including failures on identity."""
    src = tuple(range(h))
    dst = tuple(range(1, h+1))
    top = (h-1,)*h
    counts = Counter()
    days = tuple(map("".join, product("01?", repeat=h)))
    menus = {cap: menu(cap) for cap in profiles(h, h-1)}
    # Retain a bit mask per distinct proper subset of realized profiles.
    fails = {cap: set() for cap in menus}
    for rows in product(days, repeat=h):
        states = library(planar.Problem(h, src, dst, top, rows))
        counts["masks"] += 1
        for cap, catalog in menus.items():
            p = planar.Problem(h, src, dst, cap, rows)
            reached = sum(1 << i for i, f in enumerate(catalog) if image(p, f) in states)
            all_ok = reached == (1 << len(catalog))-1
            demos = pr.shifts(cap)
            require(all(image(p, f) in states for f in demos) == all_ok, "Shift tests")
            if not all_ok:
                fails[cap].add(reached)
                continue
            counts["feasible"] += 1
            code = pr.learn(p, [(f, states[image(p, f)]) for f in demos])
            free = sum(row.count("?") for row in code.problem.rows)
            counts["extra"] += free-len(code.slots)
            for f in catalog:
                word = code.emit(f)
                row = src
                for closed, mask in zip(word, code.problem.rows, strict=True):
                    require(all(c in ("?", str(int(x not in closed))) for x, c in enumerate(mask)),
                            "Demonstration lost a fixed bit")
                    row = tuple(x+int(x % h not in closed) for x in row)
                require(row == image(p, f), "Recombination failed")
                counts["profiles"] += 1
    for cap, catalog in menus.items():
        for subset in range(1 << len(catalog)):
            tests = tuple(f for i, f in enumerate(catalog) if (subset >> i) & 1)
            certifies = all(subset & ~reached for reached in fails[cap])
            require(certifies == (pr.gap(cap, tests) is None), "Diagnostic incomplete")
            counts["subsets"] += 1
            counts["sufficient"] += int(certifies)
    return dict(counts)


def main():
    for h in range(2, 8):
        print(json.dumps(dict(h=h, **certificates(h))), flush=True)
    for h in (2, 3):
        print(json.dumps(dict(black_box=h, **black_box(h))), flush=True)


if __name__ == "__main__":
    main()
