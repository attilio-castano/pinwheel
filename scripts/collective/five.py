"""What decisions can cost one more aggregate E hit on five live states?

A bit in an assignment means the request is *absent*. A column marked M
is high iff M is a subset of the omissions. Mask 0 is constant high,
-1 constant low. Each symbol is three copies plus the low boundary.
"""
from collections import deque
from dataclasses import dataclass
from itertools import permutations, product

from streaming_wire_cases import require

from .charges import measure
from .coverage_fold import pulses


# The characters a,b take value zero when the corresponding group is supplied.
PAIRS = "000a000a000a0001b0b100010001000110111"
ROOT = tuple(range(5))
LIMIT = 1_950_000


def emit(left, right):
    return PAIRS.replace("a", str(int(not left))).replace("b", str(int(not right)))


def panels():
    """Retain each visited panel, then trim exactly those unable to return."""
    hop = pulses()
    rows = [ROOT]
    index = {ROOT: 0}
    edges = []
    parent = {}
    for i, panel in enumerate(rows):
        out = {}
        for b in (0, 1):
            images, _, charges = zip(*(hop[b][j] for j in panel))
            v = tuple(sorted(images))
            if len(set(v)) != 5:
                continue
            if v not in index:
                index[v] = len(rows)
                rows.append(v)
            j = index[v]
            out[b] = j, sum(charges)
            parent.setdefault(j, []).append(i)
        edges.append(out)
    keep = {0}
    todo = [0]
    for j in todo:
        for i in parent.get(j, ()):
            if i not in keep:
                keep.add(i)
                todo.append(i)
    require((len(rows), len(keep)) == (185, 86), "New panel graph")
    return {i: {b: pair for b, pair in row.items() if pair[0] in keep}
            for i, row in enumerate(edges) if i in keep}


def quotient(edges):
    """Refine by ability to finish here, legal symbols, E price and successor."""
    labels = {i: int(i != 0) for i in edges}
    while True:
        classes, updated = {}, {}
        for i, row in edges.items():
            key = labels[i], tuple((b, labels[j], e) for b, (j, e) in row.items())
            updated[i] = classes.setdefault(key, len(classes))
        if updated == labels:
            break
        labels = updated
    grouped = {}
    for i, row in edges.items():
        record = {b: (labels[j], e) for b, (j, e) in row.items()}
        require(grouped.setdefault(labels[i], record) == record, "Not a congruence")
        require((labels[i] == 0) == (i == 0), "Spurious return")
    return tuple(grouped[i] for i in range(len(grouped)))


def distances(links):
    """Minimum signed price difference. Check the local lower bounds too."""
    d = {(0, 0): 0}
    q = deque(d)
    while q:
        i = q.popleft()
        for j, weight in links.get(i, ()):
            candidate = d[i]+weight
            if j not in d or candidate < d[j]:
                require(candidate >= -100, "Unexpected cost or negative cycle")
                d[j] = candidate
                q.append(j)
    require(d[0, 0] == 0, "Negative total around the initial panel")
    require(all(d[j] <= v+w for i, v in d.items() for j, w in links.get(i, ())),
            "Unproved edge inequality")
    return d


class Prices:
    """If the final bills agree, every comparison step must be tight."""
    def __init__(self):
        self.edges = quotient(panels())
        require(len(self.edges) == 59, "Price graph changed")
        forward = {}
        reverse = {}
        for i, a in enumerate(self.edges):
            for j, b in enumerate(self.edges):
                for lo, hi in ((0, 0), (0, 1), (1, 1)):
                    if lo not in a or hi not in b:
                        continue
                    u, e = a[lo]
                    v, f = b[hi]
                    forward.setdefault((i, j), []).append(((u, v), e-f))
                    reverse.setdefault((u, v), []).append(((i, j), e-f))
        self.pre = distances(forward)
        self.post = distances(reverse)
        self.tight = {p for p in self.pre.keys() & self.post.keys() if self.pre[p]+self.post[p] == 0}
        require(len(self.tight) == 471, "Price equality graph changed")

    def available(self, i, j, budget):
        return (i, j) in self.post and budget >= self.post[i, j]


def levels(n, terms):
    """Observe just enough rows to fix the entire monotone predicate."""
    all_missing = (1 << n)-1
    require(1 <= n <= 4 and terms and all(0 < e <= all_missing for e in terms), "Pattern")

    def yes(absent):
        return any(e & absent == 0 for e in terms)

    rows = (0, *(all_missing ^ e for e in terms if all_missing != e),
            *(a for a in range(1, all_missing) if not yes(a) and
              all(yes(a ^ (1 << i)) for i in range(n) if a >> i & 1)), all_missing)
    require(len(rows) == len(set(rows)), "Repeated rows")
    return rows, tuple(map(yes, rows))


def symmetries(n, rows, high):
    """Only relabel whole requests, preserving the tested rows and outputs."""
    for p in permutations(range(n)):
        img = [sum(1 << p[i] for i in range(n) if a >> i & 1) for a in rows]
        if set(img) != set(rows):
            continue
        route = tuple(rows.index(a) for a in img)
        if high == tuple(high[i] for i in route):
            yield route


def columns(n, rows):
    # An all-low column cannot be described by an ordinary nonnegative mask.
    return tuple(tuple(int(m & a == m) for a in rows) for m in range(-1, 1 << n))


@dataclass(frozen=True)
class Closure:
    found: bool
    states: int
    permutations: int


def decision(prices, n, terms):
    """Decide whether a positive jump of ANY size is possible.

    Index 0 has all the requests, index -1 has none. Each true row has
    to stay price-tied to the first endpoint, each false row to the last.
    Save one bit saying whether the endpoint comparison has spent slack.
    """
    rows, high = levels(n, terms)
    masks = columns(n, rows)
    perm = list(symmetries(n, rows, high))
    same = [(0, i) if high[i] else (i, -1) for i in range(1, len(rows)-1)]
    start = (0,)*len(rows)
    todo = deque([(start, False)])
    seen = set(todo)
    pre, edges = prices.pre, prices.edges
    while todo:
        before, spent = todo.popleft()
        for vec in masks:
            try:
                moves = [edges[i][b] for i, b in zip(before, vec, strict=True)]
            except KeyError:
                continue
            after, e = zip(*moves)
            if any((after[i], after[j]) not in prices.tight or
                   e[i]-e[j]+pre[before[i], before[j]] != pre[after[i], after[j]]
                   for i, j in same):
                continue
            slack = e[0]-e[-1]+pre[before[0], before[-1]]-pre[after[0], after[-1]]
            require(slack >= 0, "Negative price slack")
            key = min(tuple(after[i] for i in p) for p in perm), spent or slack > 0
            if key in seen:
                continue
            if key == (start, True):
                return Closure(True, len(seen), len(perm))
            require(len(seen) < LIMIT, "Stop before exhausting search budget")
            seen.add(key)
            todo.append(key)
    return Closure(False, len(seen), len(perm))

def shortest(prices):
    """Minimum width for one unit on AND of two requests.

    Path costs are relative to the no-request row. A lower bound on
    remaining cost for every ordered pair prunes prefixes. Identical
    panels and differences have identical continuations.
    """
    masks = columns(2, (0, 1, 2, 3))
    target = (1, 0, 0, 0)
    pairs = ((0, 1), (0, 2), (0, 3), (1, 3), (2, 3))
    root = (0, 0, 0, 0)
    todo = deque([(root, root)])
    seen = {(root, root): ""}
    while todo:
        old, bill = todo.popleft()
        for letter, vec in zip("01ab+", masks, strict=True):
            try:
                turns = [prices.edges[i][b] for i, b in zip(old, vec, strict=True)]
            except KeyError:
                continue
            new, e = zip(*turns)
            cost = tuple(d+a-e[-1] for d, a in zip(bill, e, strict=True))
            if (new, cost) in seen:
                continue
            if any(not prices.available(new[i], new[j], target[i]-target[j]-cost[i]+cost[j])
                   for i, j in pairs):
                continue
            word = seen[old, bill]+letter
            if new == root and cost == target:
                return word
            require(len(seen) < LIMIT, "Price search too large")
            seen[new, cost] = word
            todo.append((new, cost))
    raise RuntimeError("Missing two-request program")


def check_pair():
    for left, right in product((False, True), repeat=2):
        result = measure(emit(left, right))
        require(tuple(sorted(result.f)) == ROOT, "Pair lost a distinction")
        require(sum(result.e) == 59 + int(left and right), "Pair price")


PATTERNS = {
    "pair": (2, (3,)),
    "triple": (3, (7,)),
    "triangle": (3, (3, 5, 6)),
    "disjoint": (4, (3, 12)),
    "path": (4, (3, 6, 12)),
}


def main():
    prices = Prices()
    check_pair()
    word = shortest(prices)
    print("Shortest one-unit pair", word, len(word), flush=True)
    require(len(word) == len(PAIRS), "Recheck pair width")
    for name, pattern in PATTERNS.items():
        report = decision(prices, *pattern)
        print(name, report, flush=True)
        require(report.found == (name == "pair"), "Recheck graph classification")


if __name__ == "__main__":
    main()
