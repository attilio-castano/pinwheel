"""Try every assignment of one positive interval per bit, up to relabelling.

Inputs tied at the final date have to get the same output. This condition
alone is necessary and sufficient for *some* decoder. Use it directly,
without assuming a monotone decoder or a particular formula order.
"""
from itertools import permutations, product

from streaming_wire_cases import require

from . import timed_formulas as tf


def trees(order):
    if len(order) == 1:
        yield order[0]
    for i in range(1, len(order)):
        for x in trees(order[:i]):
            for y in trees(order[i:]):
                yield "&", x, y
                yield "|", x, y


def menus(order):
    if not order:
        yield ()
    for i in range(1, len(order)+1):
        for x in trees(order[:i]):
            for rest in menus(order[i:]):
                yield (x,)+rest


def targets(n):
    """All ordered trees, input orders and partitions into rules."""
    require(1 <= n <= 5, "Bounded decoder search")
    expected, cases, checks, programs = {}, 0, 0, 0
    for rules in menus(tuple(range(n))):
        plan = tf.menu(*rules)
        price = plan.limit, len(plan.groups)
        scores = []
        for word in range(1 << n):
            score = tf.winner(rules, word)
            require(score == plan.score(word), "Compiled rule disagreement")
            scores.append(score)
            checks += 1
        programs += 1
        # Rename by permuting coordinates of the independently evaluated table.
        for order in permutations(range(n)):
            table = tuple(scores[w] for w in rename(order))
            require(expected.setdefault(table, price) == price, "Ambiguous cost prediction")
            cases += 1
    return expected, (cases, programs, checks)


def rename(order):
    masks = [0]
    for i in order:
        masks.extend([v | (1 << i) for v in masks])
    return masks


def layouts(n, k):
    """After date compression each integer 1..k ends some interval.

    The cuts split sorted groups. Require a cut whenever the order drops.
    No permutations needed here because the target order is unrestricted.
    """
    require(1 <= k <= n <= 5, "Bounded layout search")
    for ends in product(range(1, k+1), repeat=n):
        if len(set(ends)) != k:
            continue
        for starts in product(*(range(end) for end in ends)):
            edges = tuple(zip(starts, ends, strict=True))
            optional = sum(1 << i for i in range(n-1) if edges[i] <= edges[i+1])
            merged = optional
            while True:
                group = [0]*k
                groups = [group]
                for i, (lo, hi) in enumerate(edges):
                    if i and not merged & (1 << (i-1)):
                        group = [0]*k
                        groups.append(group)
                    for j in range(lo, hi):
                        group[j] |= 1 << i
                yield groups, ends
                if not merged:
                    break
                merged = (merged-1) & optional


def truth_table(groups, n, k):
    """Execute by slot, using literal bitsets of drivers for each slot."""
    result = []
    for word in range(1 << n):
        j = 0
        for g in groups:
            while j < k and word & g[j]:
                j += 1
        result.append(j)
    return result


def bits(yes):
    return sum(1 << i for i, on in enumerate(yes) if on)


def compare(n, want):
    tables = tuple(want)
    size = 1 << n
    same = [[bits(t[x] == t[y] for t in tables) for y in range(x)] for x in range(size)]
    need = {(k, b): bits(i > k or j > b for i, j in want.values())
            for k in range(1, n+1) for b in range(1, n+1)}
    all_targets = (1 << len(tables))-1
    cost, useful, hits = [], 0, 0
    for k in range(1, n+1):
        count = compatible = 0
        for g, ends in layouts(n, k):
            count += 1
            times = truth_table(g, n, k)
            first = [-1]*(k+1)
            agree = all_targets
            for word, date in enumerate(times):
                if first[date] < 0:
                    first[date] = word
                else:
                    agree &= same[word][first[date]]
            # Independent check of the largest reachable date at most j.
            floor = 0
            for j, representative in enumerate(first):
                if representative >= 0:
                    floor = j
                require(times[bits(e <= j for e in ends)] == floor, "Missing canonical date")
            if agree:
                bad = agree & need[k, len(g)]
                if bad:
                    z = tables[(bad & -bad).bit_length()-1]
                    raise AssertionError((z, want[z], g, ends, times))
                compatible += 1
                hits += agree.bit_count()
                useful += 1
        cost.append((count, compatible))
    return dict(shapes=cost, circuits=sum(x for x, _ in cost), useful=useful, matches=hits)


def trial(n):
    want, (cases, programs, checks) = targets(n)
    return dict(n=n, labelled=cases, targets=len(want), programs=programs, runs=checks,
                **compare(n, want))


def main():
    for n in range(1, 6):
        print(trial(n), flush=True)


if __name__ == "__main__":
    main()
