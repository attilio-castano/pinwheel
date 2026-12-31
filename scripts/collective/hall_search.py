"""Finite checks of the Hall study. All live tables are per input word."""
from itertools import combinations, combinations_with_replacement, product

from streaming_wire_cases import require

from . import hall, hall_cost as cost


def all_rows(n, d, largest):
    """Universal optimality iff Γ-free. Compare against augmenting paths."""
    safe = failures = solves = changes = 0
    for rows in product(range(1 << n), repeat=d):
        ordered = hall.gamma(rows)
        bad = 0
        for caps in product(range(largest+1), repeat=d):
            for x in range(1 << n):
                held = hall.greedy_size(x, rows, caps)
                opt = hall.matching(x, rows, caps)
                solves += 1
                bad += int(held != opt)
                if ordered and n <= 3:
                    score = hall.sets(x, rows, caps)
                    require(score == hall.cuts(x, rows, caps), "Incorrect extreme")
                    hall.verify_changes(n, x, rows, caps, score)
                    changes += n+d+sum(c > 0 for c in caps)
        require((bad == 0) == ordered, "Γ criterion failed")
        failures += bad
        safe += int(ordered)
    return dict(n=n, d=d, cap=largest, ordered=safe, totals=1 << (n*d),
                solved=solves, suboptimal=failures, changes=changes)


def variants(n):
    for a, b in combinations_with_replacement(range(n+1), 2):
        for c in range(1, n+1):
            yield a, b, c


def deadlines(n, d):
    cases = 0
    for jobs in product(variants(n), repeat=d):
        p = hall.Day(n, jobs)
        if not p.ordered:
            continue
        require(hall.gamma(p.rows), "Deadline order")
        for x in range(1 << n):
            expect = hall.cuts(x, p.rows, p.caps)
            dates = hall.returns(n, x, jobs)
            require(hall.members(n, jobs, dates) == expect[1:], "Return answers")
            awards = tuple(hall.award(x, p.rows, p.caps))
            for pick in expect[1:]:
                hall.certify(x, p.rows, p.caps, awards, expect[0], pick)
            cases += 1
    return dict(n=n, d=d, cases=cases)


def dates(n):
    return combinations_with_replacement(range(n+1), 2)


def congruence(n):
    """Check closure of the proposed equivalence under every one-row prefix."""
    cases = 0
    for x in range(1 << n):
        for job in variants(n):
            a, b, c = job
            after = x ^ hall.first(x & hall.interval(a, b), c)
            seen = {}
            for pair in dates(n):
                key = cost.signature(n, after, pair)
                times = hall.returns(n, x, (job,), pair)
                result = hall.members(n, (job,), times), cost.signature(n, x, times[0])
                require(seen.setdefault(key, result) == result, "Unstable signature")
                cases += 1
    return cases


def messages(n, separate=True):
    maximum = cases = groups = 0
    for x in range(1 << n):
        reps = {cost.signature(n, x, pair): pair for pair in dates(n)}
        require(cost.count(n, x) == len(reps), "Wrong count")
        groups += len(reps)
        maximum = max(maximum, len(reps))
        total = None
        for s, pair in reps.items():
            day = hall.Day(n, cost.realize(n, x, pair))
            if total is None:
                total = sum(day.caps)
            require(total == sum(day.caps) and day.depth == 2 and day.ordered, "Unequal context")
            t = hall.returns(n, x, day.jobs)
            require(cost.signature(n, x, t[0]) == s, "Missing signature")
            require(hall.members(n, day.jobs, t) == hall.cuts(x, day.rows, day.caps)[1:],
                    "Wrong witness bits")
        if separate:
            for p, q in combinations(reps.values(), 2):
                cost.distinguish(n, x, p, q)
                cases += 1
    size, word = cost.maximum(n)
    require(maximum == size == cost.count(n, word), "Not attained")
    return dict(n=n, maximum=size, word=word, groups=groups, separated=cases)


def main():
    for n, cap in ((3, 3), (4, 1)):
        print("markets", all_rows(n, 3, cap), flush=True)
    print("deadlines", deadlines(3, 3), flush=True)
    for n in range(1, 8):
        print("transitions", n, congruence(n), flush=True)
    for n in range(1, 14):
        print("cost", messages(n, n <= 10), flush=True)


if __name__ == "__main__":
    main()
