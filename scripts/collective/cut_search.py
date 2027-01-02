"""Independent shift, universality and one-bit placement checks."""
from itertools import combinations, product
import json
from math import comb

from streaming_wire_cases import require
from . import catalan, catalan_search, cut_network, holds


def subsets(row):
    for n in range(len(row)+1):
        yield from map(frozenset, combinations(row, n))


def reachable(k, base, rows):
    """Play all permission patterns, retaining only different positions.

    Each entry is a whole k-label panel. All entries use the same chosen
    bits for all starts. No adjacent sorting or shift assumption.
    """
    states = {tuple(base+i for i in range(k))}
    for row in rows:
        states = {tuple(x+int(x % k not in closed) for x in before)
                  for closed in subsets(row) for before in states}
    return {tuple(x-base-len(rows) for x in end) for end in states}


def check(net, rules, available):
    k = net.k
    cells = {(i, j) for i in range(k) for j in range(i)}
    require(len(net.slots) == len(cells) and cells == {(s.i, s.j) for s in net.slots},
            "Missed threshold")
    for f in rules:
        word = net.emit(f)
        require(all(day <= allowed for day, allowed in zip(word, available, strict=True)),
                "Used a forbidden slot")
        end = holds.replay(k, word)
        got = tuple(holds.value(end, net.base+i)-net.base-net.dates for i in range(k))
        require(f == got, "Layout program disagrees with rule")
    return len(rules)


def survey(k, n):
    """All patterns of enabled or unavailable cuts, even unrelated days."""
    rules = tuple(catalan_search.rules(k))
    require(len(rules) == comb(2*k, k)//(k+1), "Wrong rule count")
    shifts = {d: tuple(max(0, i-d) for i in range(k)) for d in range(k)}
    base = 1-k
    # Ignore only the moving reference, which must advance at every step.
    days = [tuple(subsets(tuple((base+t+i) % k for i in range(1, k)))) for t in range(n)]
    layouts = complete = programs = 0
    for rows in product(*days):
        layouts += 1
        results = reachable(k, base, rows)
        can_shift = set(shifts.values()) <= results
        net = cut_network.analyze(k, base, rows)
        require((net.missing is None) == can_shift == (results == set(rules)),
                "Shift, reachability and sorting tests disagree")
        if can_shift:
            complete += 1
            programs += check(net, rules, rows)
        else:
            require(shifts[net.missing] not in results, "Claimed impossibility is achievable")
    return dict(k=k, dates=n, layouts=layouts, complete=complete, programs=programs)


def periodic(k):
    """Check the original complete frame at all alignments."""
    tests = 0
    for waits in subsets(range(k)):
        if not waits:
            continue
        wheel = holds.Wheel(k, tuple(sorted(waits)))
        n = wheel.durations()[0]
        for b in range(k):
            old = catalan.Frame(wheel, b, n)
            net = cut_network.analyze(k, b, [waits]*n)
            require(net.missing is None, "Failed the uniform-duration test")
            require(sorted((s.date, s.phase, s.i, s.j) for s in net.slots) ==
                    sorted((c.date, c.position % k, c.i, c.j) for c in old.cells),
                    "The compilers differ on a periodic layout")
            tests += 1
    return tests


def main():
    for k, n in ((2, 3), (3, 6), (4, 5), (5, 4)):
        print(json.dumps(survey(k, n)), flush=True)
    print(json.dumps({"periodic": sum(periodic(k) for k in range(2, 9))}))


if __name__ == "__main__":
    main()
