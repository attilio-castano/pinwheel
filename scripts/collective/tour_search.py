"""Minimum width for a repeated five-cycle charging one E extra on A AND B.

Search every word in {0,1,a,b,+}. First solve necessary conditions on
unlabelled panels. Then lift every surviving path to the actual permutations.
The search is independent of the stored words except for their length bounds.
"""
from collections import defaultdict, deque

from streaming_wire_cases import require

from .five import LIMIT, distances
from .five_sweep import LETTERS, LEVELS, ROOT, ROWS, effects, live_graph, pulses, tour
from .tours import BALANCED, OPEN, Tour


# The five comparable pairs in the order of omissions.
ORDERS = ((0, 1), (0, 2), (0, 3), (1, 3), (2, 3))
# Every edge of a balanced solution costs one symbol plus a linear
# combination of C differences. The combinations vanish at the end.
# These coefficients improve pruning only. The inequalities are rechecked.
WEIGHTS = ((64, -32, -32), (48, -16, -16), (32, 0, 0), (32, -16, -16),
           (32, -32, 0), (32, 0, -32), (0, 16, 16), (0, 0, 0), (16, 8, 8),
           (0, 0, 32), (0, 32, 0))
# Leave room for adjacency lists, distance tables and lookup indices.
QUOTA = LIMIT-400000


def e_bounds(rows):
    """Minimum E difference of any common suffix on two ordered panels."""
    incoming = defaultdict(list)
    for i, left in rows.items():
        for j, right in rows.items():
            for a, b in ((0, 0), (0, 1), (1, 1)):
                if a in left and b in right:
                    u, _, e, _ = left[a]
                    v, _, f, _ = right[b]
                    incoming[u, v].append(((i, j), e-f))
    return distances(incoming)


def e_graph(balance):
    """Four panels and three E differences relative to the all-absent case.

    Prune if any ordered pair lacks a return within its remaining E budget.
    Even a path detouring through the target must respect these constraints.
    """
    rows = live_graph()
    floor = e_bounds(rows)
    root = (0,)*4
    goal = (root, (1, 0, 0, 0))
    vertices = [(root, root)]
    index = {vertices[0]: 0}
    forward = defaultdict(list)
    prior = defaultdict(set)
    for s, (panels, spent) in enumerate(vertices):
        for letter, levels in zip(LETTERS, LEVELS, strict=True):
            try:
                moves = [rows[i][bit] for i, bit in zip(panels, levels, strict=True)]
            except KeyError:
                continue
            after, c, e, sign = zip(*moves)
            fee = tuple(x+y-e[-1] for x, y in zip(spent, e, strict=True))
            if any((after[i], after[j]) not in floor or
                   floor[after[i], after[j]] > int(i == 0)-fee[i]+fee[j] for i, j in ORDERS):
                continue
            state = after, fee
            if state not in index:
                require(len(vertices) < 100000, "E graph quota")
                index[state] = len(vertices)
                vertices.append(state)
            t = index[state]
            charge = tuple(x-c[-1] for x in c[:-1]) if balance else (0, 0, 0)
            parity = sum((x ^ sign[-1]) << i for i, x in enumerate(sign[:-1]))
            forward[s].append((t, charge, parity, letter))
            prior[t].add(s)
    end = index[goal]
    live = {end}
    pending = [end]
    for t in pending:
        for s in prior[t]:
            if s not in live:
                live.add(s)
                pending.append(s)
    graph = {s: [e for e in forward[s] if e[0] in live] for s in live}
    print("E graph", len(vertices), len(graph), sum(map(len, graph.values())), flush=True)
    return graph, end


def reverse(graph):
    back = defaultdict(list)
    for s, edges in graph.items():
        for t, (x, y, z), sign, letter in edges:
            back[t].append((s, (-x, -y, -z), sign, letter))
    return back


def potentials(graph, back, end, a, b, c):
    """Solve on reversed edges. Certify on original edges to check signs."""
    todo = deque([end])
    pending = {end}
    lower = {end: 0}
    while todo:
        t = todo.popleft()
        pending.remove(t)
        for s, (x, y, z), _, _ in back[t]:
            trial = 1 + lower[t] - a*x - b*y - c*z
            if s in lower and trial >= lower[s]:
                continue
            require(trial >= -10000, "Check for negative cycle")
            lower[s] = trial
            if s not in pending:
                todo.append(s)
                pending.add(s)
    require(lower[end] == 0 and len(lower) == len(graph), "Missing lower bound")
    require(all(lower[s] <= 1+a*x+b*y+c*z+lower[t] for s, edges in graph.items()
                for t, (x, y, z), _, _ in edges), "Invalid edge inequality")
    return a, b, c, lower


def move(vertex, edge):
    """Change the E vertex, three C differences and three relative signs."""
    _, a, b, c, p = vertex
    t, (x, y, z), flip, _ = edge
    return t, a+x, b+y, c+z, p ^ flip


def corridor(graph, end, width, balance):
    """Lower bound on remaining length for every feasible prefix.

    Shortest prefix distance suffices ONLY for this relaxation. The final
    pass keeps all lengths, even repeat visits to the same vertex.
    """
    rev = reverse(graph)
    bounds = ([potentials(graph, rev, end, *w) for w in WEIGHTS] if balance else [])
    start = (0, 0, 0, 0, 0)
    goal = (end, 0, 0, 0, 0)
    seen = {start: 0}
    todo = deque(seen)
    while todo:
        src = todo.popleft()
        length = seen[src]+1
        if length > width:
            break
        for edge in graph[src[0]]:
            dst = move(src, edge)
            if dst in seen:
                continue
            t, x, y, z, _ = dst
            if any(length+a*x+b*y+c*z+lower[t] > width for a, b, c, lower in bounds):
                continue
            require(len(seen) < QUOTA, "Prefix quota")
            seen[dst] = length
            todo.append(dst)
    require(goal in seen, "No solution within relaxation")
    todo = deque([goal])
    remaining = {goal: 0}
    while todo:
        dst = todo.popleft()
        cost = remaining[dst]+1
        for edge in rev[dst[0]]:
            src = move(dst, edge)
            if src in remaining or seen.get(src, width)+cost > width:
                continue
            require(len(seen)+len(remaining) < QUOTA, "Suffix quota")
            remaining[src] = cost
            todo.append(src)
    require(remaining[start] == seen[goal], "Inconsistent relaxed distances")
    print("Prefixes, live, relaxed minimum", len(seen), len(remaining), seen[goal], flush=True)
    return start, goal, remaining


def lift(graph, start, goal, remaining, width):
    """Keep all permutations, including their absolute signs, at each length."""
    tables = {}
    for letter, levels in zip(LETTERS, LEVELS, strict=True):
        tables[letter] = tuple(tuple(cell[0] for cell in pulses()[bit]) for bit in levels)
    level = {start: {(ROOT,)*4: ""}}
    previous, peak = 1, 1
    for length in range(1, width+1):
        following = {}
        count = 0
        for src, records in level.items():
            for edge in graph[src[0]]:
                dst = move(src, edge)
                if length+remaining.get(dst, width) > width:
                    continue
                letter = edge[-1]
                bucket = following.setdefault(dst, {})
                functions = tables[letter]
                for before, word in records.items():
                    after = tuple(tuple(map(f.__getitem__, row))
                                  for row, f in zip(before, functions, strict=True))
                    if after not in bucket:
                        require(len(remaining)+previous+count < QUOTA, "Lift quota")
                        bucket[after] = word+letter
                        count += 1
        peak = max(peak, previous+count)
        previous, level = count, following
        if goal in level:
            finals = level[goal]
            good = [w for result, w in finals.items() if all(map(tour, result))]
            print("Symbols, finals, tours", length, len(finals), len(good), flush=True)
            if good:
                print("Peak adjacent layers", peak)
                return min(good)
    raise RuntimeError("No tour under given bound")


def minimum(balance):
    bound = len((BALANCED if balance else OPEN).pattern)
    graph, end = e_graph(balance)
    word = lift(graph, *corridor(graph, end, bound, balance), bound)
    rows = effects(word)
    cost = tuple(sum(x.c) for x in rows)
    require(not balance or len(set(cost)) == 1, "Different C costs")
    result = Tour(word, cost, sum(rows[1].e))
    result.check()
    return result


if __name__ == "__main__":
    for balanced in (False, True):
        print(minimum(balanced), flush=True)
