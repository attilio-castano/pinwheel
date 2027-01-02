"""Compile an ordered family on any two placements on the same wheel.

A slot (t, x, i, j) releases when f[i] > j. Only these slots vary
between providers. All other decisions are public, but still cost time.
"""
from bisect import bisect_left
from dataclasses import dataclass
from functools import cached_property

from streaming_wire_cases import require

from . import catalan, holds
from .cut_network import Slot


def limit(h, bound):
    require(type(h) is int and h >= 2 and type(bound) is int and 0 <= bound < h,
            "Invalid horizon or delay")
    return tuple(min(i+bound, h-1) for i in range(h))


def shape(k, row, h):
    require(type(row) is tuple and len(row) == h and h >= 2 and
            all(type(p) is int for p in row) and all(x < y for x, y in zip(row, row[1:])) and
            row[-1] < row[0]+k, "Invalid placement")


def legal(cap):
    return catalan.ordered(cap) and all(i <= y for i, y in enumerate(cap))


def allowed(f, cap):
    return legal(f) and len(f) == len(cap) and all(x <= y for x, y in zip(f, cap))


def shift(row, delta):
    return tuple(p+delta for p in row)


def advance(k, waits, p):
    """Minimum motion preserving h distinct labels, including the wrap."""
    moved = [x+int(x % k not in waits) for x in p]
    h = len(p)
    prev = max(x+h-i-k for i, x in enumerate(moved))
    for i, x in enumerate(moved):
        moved[i] = max(prev, x)
        prev = moved[i]+1
    return tuple(moved)


def forced(wheel, src, n):
    shape(wheel.k, src, len(src))
    require(type(n) is int and n >= 0, "Invalid duration")
    waits = set(wheel.waits)
    yield src
    for _ in range(n):
        src = advance(wheel.k, waits, src)
        yield src


def before(wheel, x):
    lap, r = divmod(x, wheel.k)
    return lap*len(wheel.waits)+bisect_left(wheel.waits, r)


def span(src, dst, cap):
    return max(dst[j]-x for x, j in zip(src, cap, strict=True))


def critical(wheel, src, j, level):
    """Last necessary wait rank at label j, or None for a vacuous bound.

    For each i <= j with src[i]-i > level we need wait rank
    W(src[i])+j-i. Going back one period consumes k-h units of
    slack and gains h-m ranks. Only the more demanding end matters.
    """
    h = len(src)
    k, m = wheel.k, len(wheel.waits)
    high = None
    for i in range(j, j-h, -1):
        x = src[i % h]+(i//h)*k
        slack = x-i-level
        if slack <= 0:
            break
        if h > m:
            require(k > h, "Full wheel with forced motion cannot separate these targets")
            laps = (slack-1)//(k-h)
        else:
            laps = 0
        rank = before(wheel, x)+j-i+laps*(h-m)
        high = rank if high is None else max(high, rank)
    return high


def first(wheel, src, cap):
    """Shortest duration when we are free to choose the output placement."""
    require(legal(cap), "Invalid cap")
    shape(wheel.k, src, len(cap))
    size = 0
    for x, j in zip(src, cap, strict=True):
        rank = critical(wheel, src, j, x-j)
        if rank is not None:
            size = max(size, wheel.stop(rank)-x)
    return size


def nearest(wheel, src, dst, cap):
    """Shortest duration with output placement specified up to whole turns.

    Returns dates, turns. Apply turns to the destination before composing.
    """
    require(legal(cap), "Invalid cap")
    k, m = wheel.k, len(wheel.waits)
    shape(k, src, len(cap))
    shape(k, dst, len(cap))
    distance = span(src, dst, cap)
    turns = -(distance//k)
    for j, y in enumerate(dst):
        rank = critical(wheel, src, j, y-distance-j)
        if rank is not None:
            turns = max(turns, (rank-before(wheel, y+1))//m+1)
    return distance+k*turns, turns


def lengths(wheel, src, dst, cap):
    """Closed interval at fixed endpoints. None means no upper bound."""
    require(legal(cap), "Invalid cap")
    h = len(cap)
    k, m = wheel.k, len(wheel.waits)
    shape(k, src, h)
    shape(k, dst, h)
    upper = None
    for j, y in enumerate(dst):
        for i in range(j, j-h, -1):
            x = src[i % h]+(i//h)*k
            spare = before(wheel, y+1)-before(wheel, x)-(j-i)
            if spare <= 0 or h > m:
                laps = 0 if spare <= 0 else (spare+h-m-1)//(h-m)
                bound = y-x-(j-i)+laps*(k-h)
                upper = bound if upper is None else min(upper, bound)
    return max(0, span(src, dst, cap)), upper


@dataclass(frozen=True)
class Block:
    wheel: holds.Wheel
    src: tuple[int, ...]
    dst: tuple[int, ...]
    cap: tuple[int, ...]
    size: int

    def __post_init__(self):
        lo, hi = lengths(self.wheel, self.src, self.dst, self.cap)
        require(type(self.size) is int and lo <= self.size and (hi is None or self.size <= hi),
                "Unrealizable length at this placement")

    def then(self, dst, cap):
        n, turns = nearest(self.wheel, self.dst, dst, cap)
        return Block(self.wheel, self.dst, shift(dst, self.wheel.k*turns), cap, n)

    @cached_property
    def layout(self):
        """A public program skeleton, including all permanent denials."""
        k, n = self.wheel.k, self.size
        slots, fixed = [], []
        labels = {x: j for j, x in enumerate(self.dst)}
        prev = self.src
        for t, ref in enumerate(forced(self.wheel, self.src, n)):
            if not t:
                continue
            lane = tuple(max(x, y-n+t) for x, y in zip(ref, self.dst, strict=True))
            shape(k, lane, len(self.cap))
            masks = set()
            for i, (x, y) in enumerate(zip(prev, lane, strict=True)):
                require(y == x+1 or (x == y and x % k in self.wheel.waits), "Invalid reference")
                if x == y:
                    j = labels.get(x+n-(t-1))
                    if j is None or j > self.cap[i]:
                        masks.add(x % k)
                    else:
                        require(i < j, "Late reference")
                        slots.append(Slot(t-1, x % k, i, j-1))
            fixed.append(frozenset(masks))
            prev = lane
        expected = {(i, j) for i, v in enumerate(self.cap) for j in range(i, v)}
        require(prev == self.dst and len(slots) == len(expected) and
                {(s.i, s.j) for s in slots} == expected, "Missing threshold")
        return tuple(fixed), tuple(slots)

    def parts(self, floor=None):
        fixed, slots = self.layout
        if floor is None:
            return fixed, slots
        require(allowed(floor, self.cap), "Invalid public minimum")
        return fixed, tuple(s for s in slots if floor[s.i] <= s.j)

    def emit(self, f, *, floor=None):
        require(allowed(f, self.cap) and (floor is None or allowed(floor, f)),
                "Invalid arrival profile")
        fixed, slots = self.parts(floor)
        out = list(map(set, fixed))
        for s in slots:
            if f[s.i] <= s.j:
                out[s.date].add(s.phase)
        return tuple(map(frozenset, out))


def sparse(h, bound, *, origin=None):
    """Shortest at m=h. Explicit origin is a wait rank, not a phase."""
    cap = limit(h, bound)
    k = 2*h-1
    wheel = holds.Wheel(k, tuple(range(0, k, 2)))
    start = h-bound if origin is None else origin
    require(type(start) is int, "Invalid start")
    src = tuple(wheel.stop(i+start) for i in range(h))
    return Block(wheel, src, src, cap, span(src, src, cap))
