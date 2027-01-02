"""Compile parity of graph joins to the two-word intersection counter.

One independent owner per directed edge. Labels are 0 to n-1. A
row-major n by n bitmap is the sole private input of each owner.
No loops or isolated variables. Parallel (independent) edges are fine.

If every component admits two edge covers after ignoring leaves, emit
the optimum and a coloring the caller can check. Otherwise emit a strict
saving using the odd-cycle construction of Christandl and Zuiddam.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from math import prod

from streaming_wire_cases import require

from .triangles import cyclic


def components(edges):
    """Yield local incidence lists, retaining input edge identifiers."""
    graph = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        graph[u].append(i)
        graph[v].append(i)
    unseen = set(graph)
    for root in sorted(graph):
        if root not in unseen:
            continue
        pending = [root]
        found = {}
        while pending:
            u = pending.pop()
            if u not in unseen:
                continue
            unseen.remove(u)
            found[u] = tuple(graph[u])
            for i in graph[u]:
                pending.extend(edges[i])
        yield found


def walk(edges, graph):
    """Euler tour, with an auxiliary vertex joining odd-degree vertices."""
    high = max(graph, key=lambda u: len(graph[u]))
    odd = [u for u in graph if len(graph[u]) % 2]
    dummy = -1
    start = dummy if odd else high
    inc = defaultdict(list)
    for u, ids in graph.items():
        inc[u].extend(ids)
    links = list(edges)
    for u in odd:
        i = len(links)
        links.append((dummy, u))
        inc[dummy].append(i)
        inc[u].append(i)

    path, taken, result = [(start, None)], set(), []
    while path:
        u = path[-1][0]
        while inc[u] and inc[u][-1] in taken:
            inc[u].pop()
        if inc[u]:
            i = inc[u].pop()
            taken.add(i)
            x, y = links[i]
            path.append((y if u == x else x, i))
        else:
            v, i = path.pop()
            if i is not None:
                result.append((i, path[-1][0], v))
    return tuple(reversed(result))


def tiles(n, length):
    """Use disjoint aligned blocks of side b, largest first.

    At each smaller b, include only blocks outside the previously
    covered cube. Non-powers of two do not need zero padding.
    """
    for depth in reversed(range(n.bit_length())):
        b = 1 << depth
        q = n // b
        if q % 2:
            yield b, depth, q, q**length-(q-1)**length


def cycle_cost(n, length):
    return sum(count * (2**length-1)**d for _, d, _, count in tiles(n, length))


@dataclass(frozen=True)
class Component:
    vertices: tuple
    owners: tuple
    shared: tuple
    tour: tuple
    odd_cycle: bool
    positions: int


@dataclass(frozen=True)
class Plan:
    n: int
    edges: tuple
    blocks: tuple
    cut: tuple

    @property
    def colors(self):
        """A cut covering all shared variables, if one exists."""
        return self.cut if certified(self.edges, self.cut) else None

    @property
    def lower(self):
        """Flattening rank certified by this partition of the owners."""
        return self.n**len(crossing(self.edges, self.cut))

    @property
    def positions(self):
        return prod(b.positions for b in self.blocks)

    @property
    def direct(self):
        return self.n**sum(len(b.vertices) for b in self.blocks)

    @property
    def fits(self):
        return self.positions <= 65535

    def encoder(self, owner):
        """Return local coefficient masks and the replication schedule."""
        require(self.fits and type(owner) is int and 0 <= owner < len(self.edges),
                "Owner or stream length outside this transfer")
        stride = self.positions
        for block in self.blocks:
            stride //= block.positions
            if owner in block.owners:
                u, v = self.edges[owner]
                it = (cycle_masks(self.n, block.tour, owner, (u, v)) if block.odd_cycle
                      else direct_masks(self.n, u, v, block.shared))
                masks = tuple(it)
                require(len(masks) == block.positions, "Length disagrees with compiler")
                return Local(self.n, masks, stride, self.positions//(stride*len(masks)))
        raise RuntimeError("Owner missing from block schedule")


def crossing(edges, colors):
    """Variables touched by both teams. No graph traversal required."""
    require(colors is not None and len(colors) == len(edges) and not set(colors) - {0, 1},
            "Invalid partition of owners")
    sides = set(), set()
    for (u, v), c in zip(edges, colors, strict=True):
        sides[c].update((u, v))
    return sides[0] & sides[1]


def certified(edges, colors):
    """Check the lower-bound certificate without using the tour."""
    if colors is None or len(colors) != len(edges) or set(colors) - {0, 1}:
        return False
    seen, shared = set(), set()
    for edge in edges:
        shared.update(seen.intersection(edge))
        seen.update(edge)
    return shared == crossing(edges, colors)


def plan(n, edges):
    edges = tuple(edges)
    require(type(n) is int and n >= 2 and edges and all(
        len(e) == 2 and e[0] != e[1] and all(type(i) is int and i >= 0 for i in e)
        for e in edges), "Need binary relations between distinct variables")
    edges = tuple(tuple(e) for e in edges)
    colors = [None]*len(edges)
    blocks = []
    for graph in components(edges):
        shared = tuple(sorted(u for u, ids in graph.items() if len(ids) > 1))
        odd = len(graph) % 2 == 1 and all(len(ids) == 2 for ids in graph.values())
        tour = walk(edges, graph)
        owners = []
        for k, (i, u, v) in enumerate(tour):
            if i < len(edges):
                require({u, v} == set(edges[i]), "Wrong edge orientation")
                owners.append(i)
                colors[i] = k % 2
        length = cycle_cost(n, len(graph)) if odd else n**len(shared)
        blocks.append(Component(tuple(sorted(graph)), tuple(owners), shared, tour, odd, length))
    require(sorted(i for b in blocks for i in b.owners) == list(range(len(edges))),
            "Some relations would not be tested exactly once")
    result = Plan(n, edges, tuple(blocks), tuple(colors))
    width = sum(len(b.shared)-int(b.odd_cycle) for b in blocks)
    require(len(crossing(edges, colors)) == width and result.lower <= result.positions,
            "Invalid bound from the tour")
    return result


@dataclass(frozen=True)
class Circuit:
    inputs: int
    adds: tuple
    outputs: tuple

    def run(self, bits):
        require(len(bits) == self.inputs and set(bits) <= {"0", "1"}, "Bad local table")
        data = [int(d) for d in bits]
        for a, b in self.adds:
            data.append(data[a] ^ data[b])
        return "".join(str(data[i]) for i in self.outputs)

    def symbolic(self):
        """Recover the exact linear forms without enumerating input tables."""
        data = [1 << i for i in range(self.inputs)]
        for a, b in self.adds:
            data.append(data[a] ^ data[b])
        return tuple(data[i] for i in self.outputs)


@dataclass(frozen=True)
class Local:
    n: int
    masks: tuple
    each: int
    copies: int

    def circuit(self):
        """Share partial sums within successively smaller square blocks.

        Split nonsingleton supports along quadrant boundaries,
        preferring splits with reusable partial sums.
        """
        n = self.n
        saved, adds = {}, []

        def square(side, x, y):
            r, c = x//side*side, y//side*side
            h, w = min(side, n-r), min(side, n-c)
            rectangle = ((1 << w)-1)*(((1 << (n*h))-1)//((1 << n)-1))
            return rectangle << (r*n+c)

        def free(m):
            return m.bit_count() == 1 or m in saved

        def split(m, side):
            # At most four quadrants. Check every unordered bipartition.
            parts = []
            remaining = m
            while remaining:
                j = (remaining & -remaining).bit_length()-1
                part = remaining & square(side, *divmod(j, n))
                parts.append(part)
                remaining ^= part
            if len(parts) == 2:
                return parts[0]
            sides = [parts[0]]
            for v in parts[1:]:
                sides += [k | v for k in sides]
            return max(sides[:-1], key=lambda a: int(free(a))+int(free(m ^ a)))

        def build(m):
            if m in saved:
                return saved[m]
            j = (m & -m).bit_length()-1
            require(j >= 0, "Empty coefficient")
            if m == 1 << j:
                return j
            x, y = divmod(j, n)
            side = 1
            while 2*side < n and square(2*side, x, y) & m != m:
                side *= 2
            part = split(m, side)
            a, b = build(part), build(m ^ part)
            saved[m] = n*n+len(adds)
            adds.append((a, b))
            return saved[m]

        for m in sorted(set(self.masks), key=lambda x: (x.bit_count(), x)):
            build(m)
        emit = tuple(build(m) for m in self.masks)
        return Circuit(n*n, tuple(adds), emit)

    def encode(self, bits):
        values = self.circuit().run(bits)
        return "".join(v*self.each for v in values)*self.copies

    @property
    def xors(self):
        return len(self.circuit().adds)


def direct_masks(n, u, v, shared):
    """A variable known to only this owner can be summed out locally."""
    for labels in product(range(n), repeat=len(shared)):
        fix = dict(zip(shared, labels, strict=True))
        rows = (fix[u],) if u in fix else range(n)
        cols = (fix[v],) if v in fix else range(n)
        yield sum(1 << (i*n+j) for i, j in product(rows, cols))


def basic():
    """Read the seven triples of coefficients from the triangle encoder."""
    basis = ("1000", "0100", "0010", "0001")
    parts = []
    for role in range(3):
        codes = [cyclic(s, role) for s in basis]
        parts.append(tuple(sum(int(v) << i for i, v in enumerate(col))
                           for col in zip(*codes, strict=True)))
    return tuple(zip(*parts, strict=True))


def outer(u, v):
    return sum(1 << (2*i+j) for i, j in product(range(2), repeat=2)
               if (u >> i) & (v >> j) & 1)


def extend(m, triples):
    """Replace the first matrix by the product of three new matrices.

    If m = u v^T, the selected linear form is u^T X Y Z v.
    Otherwise use tr((m^T X) Y Z). An old coefficient A for X
    becomes m A. Each nonzero rank-one coefficient gives four
    terms and the single full-rank coefficient gives seven.
    """
    u = int(bool(m & 3))+2*int(bool(m & 12))
    v = int(bool(m & 5))+2*int(bool(m & 10))
    if m == outer(u, v):
        for i, j in product(range(2), repeat=2):
            yield outer(u, 1 << i), 1 << (2*i+j), outer(1 << j, v)
    else:
        for a, b, c in triples:
            ma = sum((sum((m >> (2*i+k)) & (a >> (2*k+j)) & 1 for k in (0, 1)) % 2)
                     << (2*i+j) for i, j in product(range(2), repeat=2))
            yield ma, b, c


def cycle_terms(length):
    """One binary position per simultaneous test on the cycle."""
    require(length >= 3 and length % 2 == 1, "Odd cycle required")
    terms = triples = basic()
    for _ in range(3, length, 2):
        terms = tuple(head+tail[1:] for tail in terms for head in extend(tail[0], triples))
    require(len(terms) == 2**length-1, "Unexpected cycle rank")
    return terms


def tile_forms(factors, depth):
    """Tensor power on local high/low bits, represented by pairs of indices."""
    options = {m: tuple(divmod(k, 2) for k in range(4) if (m >> k) & 1)
               for m in set(factors)}
    cache = {}
    for word in product(factors, repeat=depth):
        if word not in cache:
            cache[word] = tuple((sum(x << i for i, (x, _) in enumerate(pair)),
                                 sum(y << i for i, (_, y) in enumerate(pair)))
                                for pair in product(*(options[m] for m in word)))
        yield cache[word]


def cycle_masks(n, tour, owner, edge):
    length = len(tour)
    k = next(k for k, (i, _, _) in enumerate(tour) if i == owner)
    forward = edge == tour[k][1:]
    factors = tuple(term[k] for term in cycle_terms(length))
    for b, d, q, _ in tiles(n, length):
        forms = tuple(tile_forms(factors, d))
        for starts in product(range(q), repeat=length):
            if max(starts) < q-1:
                continue
            row = b*starts[k]
            col = b*starts[(k+1) % length]
            for form in forms:
                if forward:
                    yield sum(1 << ((row+x)*n+col+y) for x, y in form)
                else:
                    yield sum(1 << ((col+y)*n+row+x) for x, y in form)
