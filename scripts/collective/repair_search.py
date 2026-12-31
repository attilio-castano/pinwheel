"""Independent finite transition search for the joint-loss predictions."""
from itertools import combinations, product
from math import lcm

from streaming_wire_cases import require

from . import repair


def explore(k, d, cap):
    """Every reachable triple before exceeding a separate allowance.

    Iterate explicit grant residues z. Retain *all* joint counts.
    No coefficient, word-length or predicted price bounds are used.
    """
    size = lcm(k, d)
    todo = [(0, 0, 0)]
    seen = set(todo)
    while todo:
        a, b, j = todo.pop()
        for z in range(size):
            u = a + ((a-z) % k != 0)
            v = b + ((b-z) % d != 0)
            if u > cap or v > cap:
                continue
            state = u, v, j + ((j-z) % size != 0)
            if state not in seen:
                require(len(seen) < 1_900_000, "Exceeded partition")
                seen.add(state)
                todo.append(state)
    return seen


def comparison(k, d, cap):
    states = explore(k, d, cap)
    period = lcm(k, d)
    length = 0
    for a, b in product(range(cap+1), repeat=2):
        cost = max(j for x, y, j in states if x <= a and y <= b)
        require(cost == repair.maximum(k, d, a, b), f"Price at {k,d,a,b}")
        if k % d and d % k:
            word = repair.extremal(k, d, a, b)
            lengths = tuple(repair.loss(word, p) for p in (k, d, period))
            require(lengths == (a, b, cost) and word.count("0") == cost,
                    f"Extremizer {k,d,a,b}: {lengths}")
            length = max(length, len(word))
    return len(states), length


def run():
    peak = total = longest = 0
    for d in range(1, 11):
        for k in range(1, d+1):
            n, length = comparison(k, d, 6)
            print("pair", k, d, "states", n, "longest", length)
            peak, total, longest = max(peak, n), total+n, max(longest, length)
    print("pairs=55 prices=2695 states", total, "peak", peak, "longest", longest)
    tests = 0
    for periods in combinations(range(2, 11), 3):
        for caps in product((1, 2), repeat=3):
            price, word = repair.solve(periods, caps)
            require(all(repair.loss(word, p) <= b for p, b in zip(periods, caps, strict=True))
                    and repair.loss(word, lcm(*periods)) == price, "Bad triple")
            if all(a % b and b % a and lcm(a, b) == a*b
                   for a, b in combinations(periods, 2)):
                separate = repair.independent(periods, caps)
                require(separate.count("0") == price, "Coprime bound")
            tests += 1
    print("triple prices", tests)


if __name__ == "__main__":
    run()
