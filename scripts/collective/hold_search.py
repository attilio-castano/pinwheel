"""Independent checks of the sparse compiler and exact veto cost.

Run with PYTHONPATH=scripts python3 -m collective.hold_search.
"""
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb

from streaming_wire_cases import require

from .holds import Wheel, apply, price, prune, replay, value


def normalized(row):
    """Unique representative of a start-translation class with distance 0."""
    k = len(row)
    d = max(x-j for j, x in enumerate(row))
    return tuple(value(row, j-d) for j in range(k))


def orbit(row):
    """Further quotient by simultaneous rotations of the two coordinates."""
    return min(tuple(value(row, j+i)-i for j in range(len(row))) for i in range(len(row)))


def targets(k):
    # Each possible string of k increments with total k determines one.
    for tail in combinations_with_replacement(range(k+1), k-1):
        row = (0,)+tail
        d = max(x-j for j, x in enumerate(row))
        yield tuple(x-d for x in row)


def alphabet(waits):
    return [frozenset(held) for r in range(len(waits)+1) for held in combinations(waits, r)]


def advance(k, layer, commands):
    """Bellman update on actual words. No displacement or occupancy formula."""
    new = {}
    for row, cost in layer.items():
        for held in commands:
            nxt = tuple(x+(x % k not in held) for x in row)
            charge = cost+len(held)
            if nxt not in new or charge < new[nxt]:
                new[nxt] = charge
    return new


def verify(wheel, spec, n, both):
    k = wheel.k
    program = wheel.build(spec, n, both)
    require(both or program.output == 0, "Unexpected translation")
    word = tuple(program.word())
    require(len(word) == n and all(h.issubset(wheel.waits) for h in word), "Invalid letters")
    row = replay(k, word)
    require(program.decode(row) == spec, "Decoding failed")
    require(sum(map(len, word)) == price(row, n), "Extra veto")
    # A given trajectory pauses only on consecutive dates.
    x, moved_after_pause, paused = tuple(range(k)), set(), set()
    for h in word:
        y = apply(x, h)
        for i in range(k):
            if y[i] == x[i]:
                require(i not in moved_after_pause, "Split pause")
                paused.add(i)
            elif i in paused:
                moved_after_pause.add(i)
        x = y


def direct(wheel, specs):
    k = wheel.k
    commands = alphabet(wheel.waits)
    both_specs = {orbit(row) for row in specs}
    counts = [0, 0]
    durations = wheel.durations()
    sizes = []
    layer = {tuple(range(k)): 0}
    for n in range(max(durations)+1):
        for row, amount in layer.items():
            require(price(row, n) == amount, "Wrong minimum vetoes")
        sizes.append(len(layer))
        starts = {normalized(row) for row in layer}
        for both, total in enumerate(durations):
            actual = {orbit(row) for row in starts} if both else starts
            require((actual == (both_specs if both else specs)) == (n >= total),
                    f"Duration test failed on {wheel} at {n} dates")
            if n == total:
                for row in specs:
                    verify(wheel, row, n, both)
                    counts[both] += 1
        if n < max(durations):
            layer = advance(k, layer, commands)
    return sizes, sum(counts)


def split(wheel, n, target):
    """Compare pruning on every word and list all realizations of one lift."""
    found = []
    for word in product(alphabet(wheel.waits), repeat=n):
        row = replay(wheel.k, word)
        smaller = tuple(prune(wheel.k, word))
        require(sum(map(len, smaller)) == price(row, n), "Suboptimal denial count")
        require(all(x <= y for x, y in zip(smaller, word, strict=True)), "New veto")
        if row == target:
            found.append(word)
    require(len(found) == 1, "Expected a unique word")
    return [sorted(held) for held in found[0]]


def main():
    for k in range(2, 6):
        specs = set(targets(k))
        require(len(specs) == comb(2*k-1, k-1), "Lost a target")
        maximum, layers, words = 0, 0, 0
        for mask in range(1, 1 << k):
            wheel = Wheel(k, tuple(i for i in range(k) if mask >> i & 1))
            sizes, total = direct(wheel, specs)
            maximum = max(maximum, *sizes)
            layers += sum(sizes)
            words += total
        print(json.dumps(dict(k=k, subsets=2**k-1, classes=len(specs),
                              largest_layer=maximum, prices=layers, compiled=words)), flush=True)
    for k in (7, 9):
        wheel = Wheel(k, tuple(range(0, k, 2)))
        total = 0
        for row in targets(k):
            for both, n in enumerate(wheel.durations()):
                verify(wheel, row, n, both)
                total += 1
        print(json.dumps(dict(k=k, waits=wheel.waits, compiled=total)), flush=True)
    print(json.dumps(dict(seven=split(Wheel(7, (0, 2, 4, 6)), 3, (2, 3, 5, 5, 6, 7, 7)),
                          five=split(Wheel(5, (0,)), 7, (5, 7, 9, 9, 10)))))


if __name__ == "__main__":
    main()
