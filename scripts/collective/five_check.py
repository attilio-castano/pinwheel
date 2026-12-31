"""Independent two-out-of-three exclusion. No quotient, sender symmetry,
price cap or depth cutoff. Recompute returning panels at individual ticks.
Use a suffix potential alone. The companion forward search is in five.py.
"""
from collections import deque
from itertools import product

from streaming_wire_cases import require

from .feedback import PHASES, tick


def graph():
    """A vertex holds the five raw states in sorted order."""
    initial = tuple(sorted(PHASES))
    seen = {initial: 0}
    queue = [initial]
    edges = []
    for panel in queue:
        row = {}
        for b in range(2):
            after = set()
            cost = 0
            for state in panel:
                for level in (b, b, b, 0):
                    cost += int(not level and not state.e and state.u)
                    state = tick(state, level)
                after.add(state)
            if len(after) != 5:
                continue
            end = tuple(sorted(after))
            if end not in seen:
                seen[end] = len(queue)
                queue.append(end)
            row[b] = (seen[end], cost)
        edges.append(row)
    require(len(edges) == 185, "Unexpected panel count")
    return edges


def suffix(edges):
    """Least price of a comparable pair of suffixes ending at the root.

    None certifies no such pair. Check the terminal value and every
    backwards edge, which suffice even without minimality.
    """
    n = len(edges)
    links = []
    for i, a in enumerate(edges):
        for j, b in enumerate(edges):
            for u, v in product(a, b):
                if u > v:
                    continue
                p, x = a[u]
                q, y = b[v]
                links.append((i*n+j, p*n+q, x-y))
    cost = [None]*(n*n)
    cost[0] = 0
    for _ in range(n*n):
        changed = False
        for a, b, weight in links:
            if cost[b] is not None and (cost[a] is None or cost[a] > weight+cost[b]):
                changed = True
                cost[a] = weight+cost[b]
        if not changed:
            break
    require(cost[0] == 0 and all(cost[b] is None or
            (cost[a] is not None and cost[a] <= weight+cost[b]) for a, b, weight in links),
            "Invalid suffix control")
    return [cost[i:i+n] for i in range(0, n*n, n)]


def check():
    edges = graph()
    cost = suffix(edges)
    # Here 1 means PRESENT, unlike in the forward implementation.
    cols = [v for v in product((0, 1), repeat=8) if
            all(v[a | b] == (v[a] & v[b]) for a, b in product(range(8), repeat=2))]
    require(len(cols) == 9, "Wrong wire columns")
    tied = ((1, 0), (2, 0), (4, 0), (7, 3), (7, 5), (7, 6))
    root = (0,)*8
    seen = {(root, False)}
    queue = deque(seen)
    checked = returns = 0
    while queue:
        panel, positive = queue.popleft()
        for col in cols:
            try:
                nxt, hit = zip(*(edges[p][b] for p, b in zip(panel, col, strict=True)))
            except KeyError:  # a collision would be permanent
                continue
            if any(cost[nxt[i]][nxt[j]] is None or
                   hit[i]-hit[j]+cost[nxt[i]][nxt[j]] != cost[panel[i]][panel[j]]
                   for i, j in tied):
                continue
            future = cost[nxt[7]][nxt[0]]
            if future is None:
                continue
            slack = hit[7]-hit[0]+future-cost[panel[7]][panel[0]]
            require(slack >= 0, "Broken potential")
            checked += 1
            active = positive or slack > 0
            if nxt == root:
                returns += 1
                require(not active, "Positive gap on a complete triangle")
            if (nxt, active) not in seen:
                require(len(seen) < 1_950_000, "State budget")
                seen.add((nxt, active))
                queue.append((nxt, active))
    return len(seen), checked, returns


if __name__ == "__main__":
    print("States, viable steps, returns:", check())
