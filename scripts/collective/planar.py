"""Compile simultaneous arrivals when every slot has its own public restrictions.

A row is indexed by physical residue. '0' requires a wait, '1' an
advance and '?' allows either. The certificate has one path per cell
(input i, output j). It is checked independently of the route search.
"""
from dataclasses import dataclass

from streaming_wire_cases import require
from . import placements as pl
from .cut_network import Slot


def band(cap):
    return tuple((i, j) for i, limit in enumerate(cap) for j in range(i, limit+1))


def runs(cap):
    """All maximal runs of admissible cells on a strict diagonal."""
    for shift in range(1, len(cap)):
        starts = []
        for i in range(len(cap)+1):
            if i < len(cap) and i+shift <= cap[i]:
                starts.append((i, i+shift))
            elif starts:
                yield tuple(starts)
                starts = []


def above(path):
    return tuple(x+1 for x in path)


def update(left, right):
    return tuple(map(max, left, right))


@dataclass(frozen=True)
class Problem:
    k: int
    src: tuple[int, ...]
    dst: tuple[int, ...]
    cap: tuple[int, ...]
    rows: tuple[str, ...]

    def __post_init__(self):
        require(type(self.k) is int and self.k >= 2 and pl.legal(self.cap), "Invalid cap or wheel")
        pl.shape(self.k, self.src, len(self.cap))
        pl.shape(self.k, self.dst, len(self.cap))
        require(type(self.rows) is tuple and all(type(row) is str and len(row) == self.k and
                set(row) <= {"0", "1", "?"} for row in self.rows), "Invalid mask")

    @property
    def h(self):
        return len(self.cap)

    @property
    def n(self):
        return len(self.rows)

    def least(self, i, j, floor):
        """Pointwise lowest viable path, linear in dates.

        Work backwards with the interval of viable positions. Every
        interior position has a successor in that interval. Only the
        two ends need testing. Then take the lowest viable steps.
        """
        start, finish = self.src[i], self.dst[j]
        if floor[-1] > finish:
            return None
        lo = hi = finish
        bound = [finish]
        for t in reversed(range(self.n)):
            can_go = self.rows[t][(lo-1) % self.k] != "0"
            must_go = self.rows[t][hi % self.k] == "1"
            lo = max(floor[t], lo-int(can_go))
            hi -= int(must_go)
            if hi < lo:
                return None
            bound.append(lo)
        if not lo <= start <= hi:
            return None
        path = [start]
        for t in range(self.n):
            x = path[-1]
            path.append(max(x+int(self.rows[t][x % self.k] == "1"), bound[-2-t]))
        return tuple(path)

    def anchor(self):
        """The least identity paths, ordered through the wrap."""
        first = (self.src[0],)*(self.n+1)
        while True:
            floor = first
            paths = []
            for i in range(self.h):
                path = self.least(i, i, floor)
                if path is None:
                    return None
                paths.append(path)
                floor = above(path)
            wrap = pl.shift(floor, -self.k)
            if all(x <= y for x, y in zip(wrap, paths[0])):
                return tuple(paths)
            first = update(first, wrap)

    def obstruction(self):
        """First failed test, or None when a private code exists."""
        ref = self.anchor()
        if ref is None:
            return tuple((i, i) for i in range(self.h))
        for row in runs(self.cap):
            floor = ref[row[0][0]]
            for i, j in row:
                path = self.least(i, j, update(floor, ref[i]))
                if path is None:
                    return row
                # Clip the upper boundary using identity. Since ref[j]
                # may end at the same target, this keeps both endpoints.
                path = tuple(map(min, path, ref[j]))
                floor = above(path)
        return None

    def compile(self):
        """One least path per cell. Each path needs only one earlier bound.

        In row i > 0 the cell (i-1, min(j-1, cap[i-1])) dominates
        every strict predecessor. Clipping to the anchor strip keeps
        physical slots at the two ends of the turn distinct.
        """
        ref = self.anchor()
        require(ref is not None, "No separated identity")
        paths = {}
        for i, j in band(self.cap):
            floor = ref[0] if i == 0 else above(paths[i-1, min(j-1, self.cap[i-1])])
            path = self.least(i, j, floor)
            require(path is not None and all(x <= y for x, y in zip(path, ref[-1])),
                    f"No disjoint routing through cell {(i, j)}")
            paths[i, j] = path
        return verify(self, paths)


def directions(k, paths):
    result = {}
    for cell, path in paths.items():
        for t, (x, y) in enumerate(zip(path, path[1:])):
            result.setdefault((t, x % k), ([], []))[y-x].append(cell)
    return result


@dataclass(frozen=True)
class Program:
    problem: Problem
    paths: dict[tuple[int, int], tuple[int, ...]]
    fixed: tuple[frozenset[int], ...]
    slots: tuple[Slot, ...]

    def emit(self, f):
        require(pl.allowed(f, self.problem.cap), "Profile outside the public interval")
        rows = list(map(set, self.fixed))
        for s in self.slots:
            if f[s.i] <= s.j:
                rows[s.date].add(s.phase)
        return tuple(map(frozenset, rows))


def verify(problem, paths):
    """Check all cells and the universal decision constraints.

    The bit at a slot must be forced by f(i)=j alone for every path
    visiting it. Checking the inequalities below suffices for all maps.
    """
    k = problem.k
    require(set(paths) == set(band(problem.cap)), "Wrong routing domain")
    for (i, j), path in paths.items():
        require(len(path) == problem.n+1 and path[0] == problem.src[i] and
                path[-1] == problem.dst[j] and all(type(x) is int for x in path),
                "Wrong endpoints")
        for t, (x, y) in enumerate(zip(path, path[1:])):
            require(y-x in (0, 1) and problem.rows[t][x % k] in ("?", str(y-x)),
                    "Unavailable edge")
    fixed = [{x for x, bit in enumerate(row) if bit == "0"} for row in problem.rows]
    slots = []
    for (t, x), (wait, go) in directions(k, paths).items():
        if not go:
            fixed[t].add(x)
        elif wait:
            a = max(i for i, j in go)
            b = min(j for i, j in go)
            require(all(i >= a and j < b for i, j in wait), "Inconsistent directions")
            slots.append(Slot(t, x, a, b-1))
    require(len(slots) == len(paths)-problem.h, "Duplicate comparisons")
    require({(s.i, s.j+1) for s in slots} ==
            {(i, j) for i, j in paths if i < j}, "Wrong thresholds")
    return Program(problem, dict(paths), tuple(map(frozenset, fixed)), tuple(slots))
