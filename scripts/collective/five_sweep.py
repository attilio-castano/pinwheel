"""A single traversal of five possible starting states.

A, B are masks. Use a, b for their voltages and + for the voltage on
the union. A bit of the row index means the corresponding role is missing.
"""
from collections import deque
from itertools import permutations

from streaming_wire_cases import require

from .charges import Effect, measure
from .coverage_fold import pulses, trial
from .five import LIMIT, PAIRS, ROOT, Prices, columns, distances, panels
from .unanimity import compose


LETTERS = "01ab+"
ROWS = tuple(range(4))
LEVELS = columns(2, ROWS)


def expand(pattern, row):
    require(row in ROWS, "Unknown input")
    return "".join(str(LEVELS[LETTERS.index(c)][row]) for c in pattern)


def action(word):
    eff = Effect(*zip(*(trial(i, word) for i in ROOT)))
    require(tuple(sorted(eff.f)) == ROOT, "Not a permutation")
    return eff


def effects(pattern):
    return tuple(action(expand(pattern, row)) for row in ROWS)


def parity(f):
    return sum(i > j for k, i in enumerate(f) for j in f[k+1:]) % 2


def tour(f):
    orbit = {0}
    i = 0
    for _ in range(4):
        i = f[i]
        orbit.add(i)
    return len(orbit) == 5 and f[i] == 0


def audit(pattern):
    """Check both bills and state from every start with raw clock steps."""
    c = e = None
    for row in ROWS:
        w = expand(pattern, row)
        actual = measure(w)
        require(actual == action(w) and tour(actual.f), "Need a complete cycle")
        if not row:
            c, e = sum(actual.c), sum(actual.e)-1
        expect = Effect(ROOT, (c,)*5, (e+int(row == 0),)*5)
        require(measure(w*5) == expect, "Repeated word did not pay exactly one premium")
    return 5*len(pattern), c, e


def live_graph():
    """Add C and permutation parity to the live unordered panels."""
    valid = panels()
    groups, edges = {0: ROOT}, {}
    pending = [0]
    for i in pending:
        edges[i] = {}
        for b, (j, bill) in valid[i].items():
            v, c, e = zip(*(pulses()[b][s] for s in groups[i]))
            target = tuple(sorted(v))
            if j not in groups:
                pending.append(j)
            require(groups.setdefault(j, target) == target and sum(e) == bill, "Panel mismatch")
            edges[i][b] = (j, sum(c), sum(e), parity(v))
    require(set(groups) == set(valid), "Lost a live panel")
    return edges


def tied_graph():
    graph = live_graph()
    forward, back = {}, {}
    for i, row in graph.items():
        for j, col in graph.items():
            for a, b in ((0, 0), (0, 1), (1, 1)):
                if a not in row or b not in col:
                    continue
                x, c, e, p = row[a]
                y, d, f, q = col[b]
                forward.setdefault((i, j), []).append(((x, y), d-c, e-f, p ^ q, str(a), str(b)))
                back.setdefault((x, y), []).append(((i, j), e-f))
    post = distances(back)
    return {src: tuple((dst, dc, dp, a, b) for dst, dc, de, dp, a, b in steps
                       if dst in post and de+post[dst] == post[src])
            for src, steps in forward.items() if src in post}


def corrections(width):
    """Shortest ordered repairs with a given C difference and relative sign.

    Record H minus L on C. All accepted words have zero difference on E.
    """
    graph = tied_graph()
    root = ((0, 0), 0, 0)
    pending = deque([root])
    seen = {root: ("", "")}
    repairs = {}
    while pending:
        state = pending.popleft()
        key, charge, sign = state
        left, right = seen[state]
        if key == (0, 0):
            repairs[charge, sign] = left, right
        if len(left) >= width:
            continue
        for target, d, flip, a, b in graph.get(key, ()):
            new = (target, charge+d, sign ^ flip)
            if new not in seen:
                require(len(seen) < LIMIT, "Too many correction states")
                pending.append(new)
                seen[new] = (left+a, right+b)
    return repairs, len(seen)


def common_words():
    """All shortest unrestricted suffix lengths, one word per permutation."""
    table = pulses()
    seen = {ROOT: ""}
    queue = deque([ROOT])
    result = {}
    while queue and len(result) < 120:
        now = queue.popleft()
        if tuple(sorted(now)) == ROOT:
            result[now] = seen[now]
        for b in range(2):
            image = tuple(table[b][i][0] for i in now)
            if image in seen or len(set(image)) != 5:
                continue
            require(len(seen) < 120*185, "Too many distinct panels")
            seen[image] = seen[now]+str(b)
            queue.append(image)
    require(len(result) == 120, "Missing permutations")
    return result


def required(rows):
    """Fix the four C sums and parities by inverting the subset sums.

    The a and b corrections see H on their respective single absence, the
    + correction sees H only on joint absence. All three otherwise see L.
    """
    c = [sum(x.c) for x in rows]
    p = [parity(x.f) for x in rows]
    return ((c[0]-c[1], p[0] ^ p[1]),
            (c[0]-c[2], p[0] ^ p[2]),
            (c[1]+c[2]-c[0]-c[3], p[0] ^ p[1] ^ p[2] ^ p[3]))


def select(mask, pair):
    return "".join(x if x == y else mask for x, y in zip(*pair, strict=True))


def repair(pattern, table, last):
    """Keep one shortest C/sign fix for each mask and try all their orders."""
    rows = effects(pattern)
    bills = required(rows)
    if not all(pair in table for pair in bills):
        return
    parts = tuple(select(m, table[q]) for m, q in zip("ab+", bills, strict=True))
    steps = tuple(effects(s) for s in parts)
    for order in permutations(range(3)):
        out = rows
        for i in order:
            out = tuple(x.then(y) for x, y in zip(out, steps[i], strict=True))
        require(len({(sum(x.c), parity(x.f)) for x in out}) == 1, "Bad corrections")
        for perm, suffix in last.items():
            if all(tour(compose(o.f, perm)) for o in out):
                yield pattern+"".join(parts[i] for i in order)+suffix
                break


def shortest_cores():
    """All shortest words for the unit premium, keeping ties as a DAG."""
    prices = Prices()
    root = (0,)*4
    start, stop = (root, root), (root, (1, 0, 0, 0))
    pairs = ((0, 1), (0, 2), (0, 3), (1, 3), (2, 3))
    todo = deque([start])
    depth = {start: 0}
    back = {}
    while todo:
        key = todo.popleft()
        if depth[key] >= len(PAIRS):
            break
        states, costs = key
        for letter, vec in zip(LETTERS, LEVELS, strict=True):
            try:
                turns = [prices.edges[i][b] for i, b in zip(states, vec, strict=True)]
            except KeyError:
                continue
            new, e = zip(*turns)
            bill = tuple(d+a-e[-1] for d, a in zip(costs, e, strict=True))
            if any(not prices.available(new[i], new[j], int(i == 0)-bill[i]+bill[j])
                   for i, j in pairs):
                continue
            dest = new, bill
            if dest not in depth:
                require(len(depth) < LIMIT, "Core graph limit")
                depth[dest] = depth[key]+1
                todo.append(dest)
            if depth[dest] == depth[key]+1:
                back.setdefault(dest, []).append((key, letter))
    require(depth[stop] == len(PAIRS), "Revisit core length")

    def walk(end):
        if end == start:
            yield ""
        else:
            for prior, letter in back[end]:
                for prefix in walk(prior):
                    yield prefix+letter

    yield from walk(stop)


def search(width=256):
    table, count = corrections(width)
    last = common_words()
    print("Correction search", count, "states", len(table), "price/parity pairs", flush=True)
    options = list(repair(PAIRS, table, last))
    for need in required(effects(PAIRS)):
        print("Required", need, table.get(need))
    if options:
        basic = min(options, key=lambda s: (len(s), s))
        print("Original core", len(basic), basic, audit(basic), flush=True)
    best = None
    seen = 0
    for core in shortest_cores():
        seen += 1
        require(seen <= 20000, "Stop after 20000 shortest cores")
        for pattern in repair(core, table, last):
            if best is None or (len(pattern), pattern) < (len(best), best):
                best = pattern
    require(best is not None, "No complete family in this search")
    print("Cores inspected", seen, "best within template", len(best), best, audit(best))
    return best


if __name__ == "__main__":
    search()
