"""Decode the final phase and two independent guard match counts.

The source holds X low after the last symbol. C releases on completion
and E sinks after a single fetch tick. Observations are post-edge BUSY
falls relative to that first raw sample. See DrainKey.lean.
"""
from dataclasses import dataclass
from functools import cache

from streaming_wire_cases import require

from .feedback import IDENTITY


@dataclass(frozen=True)
class Curve:
    cut: int
    early: int
    single: int
    later: int
    base: int
    hold: int
    delay: int
    join: int
    spent_c: int
    spent_e: int

    @property
    def key(self):
        return self.join % 12

    def delays(self, left, right):
        require(type(left) is type(right) is int and min(left, right) > 0, "Need positive reserves")
        c = self.early if left <= self.cut else self.single if right == 1 else self.later
        e = min(max(0, right-self.hold), max(0, left-self.delay)//2)
        return 6*left+c-2, 11*right+self.base+e

    def invert(self, x, y):
        left = (x+2-self.early)//6
        t = y-self.base
        right = max((t+self.hold)//12, (t-max(0, left-self.delay)//2)//11)
        require(min(left, right) > 0 and self.delays(left, right) == (x, y), "Invalid pair of stops")
        return left, right


# Indices in feedback.graph(). The coefficients, including the time and
# costs of reaching phase zero, are rechecked in PinwheelWitness.Drain.
ROWS = (
    Curve(0, 1, 1, 1, 10, 0, 0, 0, 0, 0),
    Curve(2, 5, 6, 7, 6, 2, 2, 30, 4, 3),
    Curve(2, 1, 2, 3, 2, 2, 2, 26, 4, 3),
    Curve(0, 0, 0, 0, 4, 1, 1, 5, 1, 1),
    Curve(0, 5, 5, 5, 3, 1, 0, 4, 0, 1),
    Curve(0, 3, 3, 3, 7, 1, 1, 8, 1, 1),
    Curve(1, 3, 5, 5, 9, 1, 1, 22, 3, 2),
    Curve(0, 2, 2, 2, 0, 1, 0, 1, 0, 1),
    Curve(0, 5, 5, 5, 3, 1, 0, 4, 0, 1),
    Curve(0, 7, 7, 7, 5, 1, 0, 18, 2, 2),
    Curve(0, 4, 4, 4, 8, 1, 1, 9, 1, 1),
    Curve(1, 5, 6, 6, 10, 1, 1, 23, 3, 2),
    Curve(0, 3, 3, 3, 1, 1, 0, 14, 2, 2),
    Curve(0, 0, 0, 0, 4, 1, 1, 5, 1, 1),
    Curve(1, 1, 2, 2, 6, 1, 1, 19, 3, 2),
    Curve(0, 5, 5, 5, 9, 1, 1, 10, 1, 1),
    Curve(0, 2, 2, 2, 0, 1, 0, 1, 0, 1),
    Curve(0, 1, 1, 1, 5, 1, 1, 6, 1, 1),
    Curve(0, 4, 4, 4, 2, 1, 0, 15, 2, 2),
    Curve(0, 5, 5, 5, 3, 1, 0, 4, 0, 1),
    Curve(0, 1, 1, 1, 5, 1, 1, 6, 1, 1),
    Curve(0, 3, 3, 3, 1, 1, 0, 2, 0, 1),
    Curve(0, 0, 0, 0, 9, 0, 0, 11, 2, 1),
    Curve(0, 0, 0, 0, 10, 1, 2, 23, 4, 2),
    Curve(0, 3, 3, 3, 1, 1, 0, 2, 0, 1),
    Curve(0, 5, 5, 5, 3, 1, 0, 4, 0, 1),
    Curve(0, 5, 5, 5, 9, 1, 1, 10, 1, 1),
    Curve(1, 5, 6, 6, 10, 1, 1, 23, 3, 2),
    Curve(0, 2, 2, 2, 6, 1, 1, 7, 1, 1),
    Curve(0, 7, 7, 7, 5, 1, 0, 18, 2, 2),
    Curve(0, 2, 2, 2, 6, 1, 1, 19, 3, 2),
    Curve(0, 4, 4, 4, 2, 1, 0, 3, 0, 1),
    Curve(0, 5, 5, 5, 3, 1, 0, 4, 0, 1),
    Curve(0, 4, 4, 4, 2, 1, 0, 15, 2, 2),
    Curve(0, 0, 0, 0, 9, 0, 0, 11, 2, 1),
    Curve(0, 0, 0, 0, 10, 1, 2, 23, 4, 2),
)
FULL = (0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 18)


@cache
def box():
    table = {}
    for row in ROWS:
        for left in range(1, 10):
            for right in range(1, 6):
                k = table.setdefault(row.delays(left, right), row.key)
                require(k == row.key, "Ambiguous phase at small reserves")
    return table


def phase_key(x, y):
    """Batch the 12-clock turns, then finish at most one side."""
    require(type(x) is type(y) is int and min(x, y) >= 0, "Expected two clock counts")
    if x >= 30 and y >= 35:
        turns = 1+min((x-30)//12, (y-35)//12)
        x -= 12*turns
        y -= 12*turns
    if x >= 54:
        x -= 6*(1+(x-54)//6)
    if y >= 59:
        y -= 11*(1+(y-59)//11)
    require((x, y) in box(), "Unknown completion times")
    return box()[x, y]


def decode(dc, de, panel=IDENTITY):
    """Return the row and both remaining credits. The default covers
    the five programmable states. A panel may contain up to twelve.
    """
    index = {}
    for i in panel:
        require(type(i) is int and i in range(len(ROWS)), "Invalid state")
        k = ROWS[i].key
        require(k not in index, "Ambiguous panel")
        index[k] = i
    k = phase_key(dc, de)
    require(k in index, "Unknown final phase")
    i = index[k]
    return i, *ROWS[i].invert(dc, de)


def charges(dc, de, credits, panel=IDENTITY):
    i, c, e = decode(dc, de, panel)
    a, b = credits
    require(a >= c and b >= e, "More remaining than supplied")
    return i, a-c, b-e
