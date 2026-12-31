"""Search actual slot choices for minimum time to the maximum joint loss."""
from collections import deque
from itertools import combinations, product
from math import lcm

from streaming_wire_cases import require

from . import packing, repair


def trace(parent, node):
    result = []
    while parent[node] is not None:
        node, bit = parent[node]
        result.append(bit)
    return "".join(reversed(result))


def search(periods, cap, budget):
    """Return (max price, negative shortest length, witness) by exact losses.

    Every node has one cooldown and one accumulated loss per observer.
    No price, formula, packing or expected length enters the search.
    A terminal state is allowed at every step, even inside a blackout.
    """
    all_periods = (*periods, lcm(*periods))
    zero = (0,)*len(all_periods)
    start = zero, zero
    parent = {start: None}
    queue = deque([(start, 0)])
    best = {}
    while queue:
        node, time = queue.popleft()
        wait, counts = node
        key, objective = counts[:-1], (counts[-1], -time)
        if key not in best or objective > best[key][0]:
            best[key] = objective, node
        veto = tuple(q-1 if q else d-1 for q, d in zip(wait, all_periods, strict=True))
        opened = tuple(max(q-1, 0) for q in wait)
        losses = tuple(a+(q > 0) for q, a in zip(wait, counts, strict=True))
        for bit, child in (("1", (veto, counts)), ("0", (opened, losses))):
            if child in parent or any(b > cap for b in child[1][:-1]):
                continue
            require(len(parent) < 1_900_000, "State limit")
            require((len(parent)+1)*2*len(all_periods) <= budget, "Slot limit")
            parent[child] = node, bit
            queue.append((child, time+1))
    return {k: (p, trace(parent, n)) for k, (p, n) in best.items()}, len(parent)


def comparison(periods, cap, budget=80_000_000):
    by_loss, states = search(periods, cap, budget)
    strides = (*periods, lcm(*periods))
    cost = 2*states*len(strides)
    tests = saved = longest = 0
    for caps in product(range(cap+1), repeat=len(periods)):
        (best, negative), witness = max(
            result for key, result in by_loss.items()
            if all(u <= v for u, v in zip(key, caps, strict=True)))
        require(len(witness) == -negative, "Broken predecessor")
        if len(periods) == 2:
            program = packing.pair(*periods, *caps)
            previous = repair.extremal(*periods, *caps)
        else:
            program = packing.emit(periods, caps)
            previous = repair.independent(periods, caps)
        cost += (len(witness)+len(program)+len(previous))*len(strides)
        require(cost <= budget, "Comparison slot limit")
        for word in (witness, program, previous):
            values = tuple(repair.loss(word, k) for k in strides)
            require(all(u <= v for u, v in zip(values[:-1], caps, strict=True))
                    and values[-1] == best, f"Price mismatch {periods, caps, values, best, word}")
        require(program.count("0") == best and len(program) == -negative,
                f"Failed optimum {periods, caps, best, -negative, program, witness}")
        saved = max(saved, len(previous)-len(program))
        longest = max(longest, len(program))
        tests += 1
    return states, cost, tests, saved, longest


def main():
    sets = [(ds, 3) for ds in combinations(range(2, 11), 2) if ds[1] % ds[0]]
    sets += [((2, 3, 5), 3), ((3, 4, 5), 2), ((2, 3, 7), 2), ((4, 5, 7), 1)]
    states = peak = checks = tests = saved = longest = 0
    for periods, cap in sets:
        n, cost, count, gain, size = comparison(periods, cap, 80_000_000-checks)
        print(periods, cap, "states", n, "slots", cost, "cases", count, "saved", gain,
              "longest", size, flush=True)
        states += n
        checks += cost
        tests += count
        peak, saved, longest = max(peak, n), max(saved, gain), max(longest, size)
    print("partitions", len(sets), "states", states, "peak", peak, "slots", checks,
          "cases", tests, "saved", saved, "longest", longest)


if __name__ == "__main__":
    main()
