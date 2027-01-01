"""Exhaust the one-hot target metric independently of the compiler."""
from collections import Counter, deque
from itertools import product
import json

from streaming_wire_cases import require

from .revival import cost, step, table, targets


def minimum(q):
    """BFS on simultaneous images of each singleton. No blank commands."""
    require(1 <= q <= 4, "State budget")
    full = (1 << q)-1
    singles = tuple(1 << i for i in range(q))
    ops = sorted({tuple(full if x == 0 else x & ~d if x & a else x
                        for x in range(full+1)) for a, d in product(range(full+1), repeat=2)})
    todo = deque([singles])
    distance = {singles: 0}
    counts = Counter()
    transitions = 0
    while todo:
        row = todo.popleft()
        d = distance[row]
        if all(x in singles for x in row):
            f = tuple(x.bit_length()-1 for x in row)
            require(d == cost(f), f"Unexpected minimum {q} {f} {d}")
            counts[d] += 1
            if sum(counts.values()) == q**q:
                break
        for op in ops:
            reached = tuple(op[x] for x in row)
            transitions += 1
            if reached not in distance:
                distance[reached] = d+1
                todo.append(reached)
    require(sum(counts.values()) == q**q, "Unreachable map")
    return dict(parties=q, operators=len(ops), reached=len(distance),
                transitions=transitions, lengths=dict(sorted(counts.items())))


def verify(q):
    require(1 <= q <= 6, "Table budget")
    counts = Counter()
    checks = 0
    for f in product(range(q), repeat=q):
        order = targets(f)
        require(all(f[y] not in order[i+2:] for i, y in enumerate(order)),
                "Destination passed too soon")
        yes = table(f)
        no = table(f, False)
        require(len(yes) == len(no) == cost(f), "Cost")
        require(all((a.offer, a.drop) == (b.offer, b.drop) for a, b in zip(yes, no, strict=True))
                and sum(a != b for a, b in zip(yes, no, strict=True)) == len(order), "Edits")
        for x in range(q):
            live = idle = 1 << x
            for a, b in zip(yes, no, strict=True):
                live = step(live, q, a)
                idle = step(idle, q, b)
                checks += 2
            require(live == 1 << f[x] and idle == 1 << x, "Wrong map")
        counts[len(yes)] += 1
    return dict(parties=q, maps=sum(counts.values()), transitions=checks,
                lengths=dict(sorted(counts.items())))


if __name__ == "__main__":
    print(json.dumps({"bfs": [minimum(q) for q in range(1, 5)],
                      "tables": [verify(q) for q in range(1, 7)]}, sort_keys=True))
