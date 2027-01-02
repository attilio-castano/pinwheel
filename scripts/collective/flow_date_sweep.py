"""Synthesize and check a third of all two-input ternary tables. Run with 0, 1 or 2."""
from collections import Counter
from itertools import product
import sys

from collective.flow_date_table import Specification
from collective.flow_dates import Date
from streaming_wire_cases import require


def prefix(rows, d):
    for t in range(4):
        groups = {}
        for k, a in rows:
            seen = tuple(min(t+1, i) for i in k)
            v = min(t+1, a+d)
            if groups.setdefault(seen, v) != v:
                return False
    return True


def sweep(start):
    grid = tuple(product(range(3), repeat=2))
    variables = (Date("a", 2), Date("b", 2))
    total = Counter()
    worst = [0]*4
    for data in product(range(3), repeat=8):
        rows = tuple(zip(grid, (start,)+data, strict=True))
        q = Specification(variables, rows)
        d = int(not prefix(rows, 0))
        require(q.minimum() == d and prefix(rows, d), "Incorrect shift")
        plan = q.verify(d)
        total[d] += 1
        total["visits"] += len(plan.units)*len(grid)
        bill = len(plan.units), plan.depth, plan.nets, max(len(u.inputs) for u in plan.units)
        worst = list(map(max, zip(worst, bill, strict=True)))
        require(total["visits"] <= 50_000_000, "Partition too large")
    print(start, dict(total), worst)


if __name__ == "__main__":
    sweep(int(sys.argv[1]))
