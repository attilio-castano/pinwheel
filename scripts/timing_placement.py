"""Assign scarce D-buffer sites without moving a clock or register.

A slot is either four passive sites or one dedicated four-site RESET_B
tie-high. Reserve nearby surviving sources for small reset clusters in
the same auction as the data buffers. Only a displaced tie's load moves.
The assignment is a wire-length heuristic. It makes no timing claim.
"""
from collections import defaultdict, deque

from streaming_8x4_e982_native import require


def distance(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1])


def partition(points, names, capacity):
    """Spatial median cuts, balanced by the number of groups on each side."""
    count = (len(names) + capacity - 1) // capacity
    if count == 1:
        return [names]
    axis = max((0, 1), key=lambda i: max(points[k][i] for k in names) - min(points[k][i] for k in names))
    order = sorted(names, key=lambda k: (points[k][axis], k))
    mid = (count // 2) * capacity
    return partition(points, order[:mid], capacity) + partition(points, order[mid:], capacity)


def auction(costs, step=80):
    """Sparse deterministic auction with bounded effort, integer squared micron costs."""
    waiting = deque(sorted(costs))
    price, owners = {}, {}
    for _ in range(200 * len(costs)):
        if not waiting:
            return {v: k for k, v in owners.items()}
        key = waiting.popleft()
        best = second = 1 << 60
        slot = None
        for cost, candidate in costs[key]:
            if cost >= second:
                break
            bid = cost + price.get(candidate, 0)
            if bid < best:
                second, best, slot = best, bid, candidate
            elif bid < second:
                second = bid
        require(slot is not None, f"No local site for {key}")
        if slot in owners:
            waiting.append(owners[slot])
        price[slot] = price.get(slot, 0) + step + min(10000, second - best)
        owners[slot] = key
    raise ValueError("Placement auction exhausted its budget")


def assign(slots, data, reset, capacity=6, radius=240000, close=()):
    """Slot keys are dedicated reset pins or passive IDs. All coordinates are nm."""
    require(0 < capacity <= 7 and reset and data and set(reset) <= slots.keys(),
            "Invalid reset inventory or capacity")
    priority = set(close)
    require(priority <= data.keys(), "Missing priority data pin")
    groups = partition(reset, sorted(reset), capacity)
    centers = {i: tuple(sum(reset[k][j] for k in names) // len(names) for j in (0, 1))
               for i, names in enumerate(groups)}
    centers.update(data)
    # Use fixed bins, retaining all tie sites. Extra slots near the empty
    # periphery have negligible value once each bin has dozens of sites.
    bins = defaultdict(list)
    pitch = 40000
    for k in sorted(slots, key=lambda k: (k not in reset, k)):
        x, y = slots[k]
        bucket = bins[x // pitch, y // pitch]
        if k in reset or len(bucket) < 36:
            bucket.append(k)
    reach = (radius + pitch - 1) // pitch
    costs = {}
    for key, (x, y) in centers.items():
        row = []
        donor = isinstance(key, int)
        for u in range(x // pitch - reach, x // pitch + reach + 1):
            for v in range(y // pitch - reach, y // pitch + reach + 1):
                for k in bins.get((u, v), ()):
                    tie = k in reset
                    if donor and not tie:
                        continue
                    d = distance((x, y), slots[k])
                    if key in priority and d > 16000:
                        continue
                    if d <= radius:
                        cost = d * d // 1000000
                        if donor:
                            cost *= 2
                        elif tie:
                            cost += 250
                        if key in priority:
                            cost += 100 * (d // 1000) ** 2
                        row.append((cost, k))
        costs[str(key)] = sorted(row)
    placement = auction(costs)
    chosen = {k: placement[k] for k in data}
    displaced = set(chosen.values()) & reset.keys()
    moved = {k: placement[str(i)] for i, group in enumerate(groups) for k in group if k in displaced}
    require(len(set(chosen.values())) == len(data) and moved.keys() == displaced and
            not (set(moved.values()) & displaced), "Overlapping placement or missing reset")
    return chosen, moved
