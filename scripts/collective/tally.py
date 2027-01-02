"""Shared active-low line and two stride counters. H, B, A, - denote both, B, A, neither.

Local words contain those same four letters. A member can offer either or
both resources, including different roles in different calendar positions.
Only the total and two BUSY dates relative to the public end enter read().
"""
from dataclasses import dataclass
from math import gcd

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from . import sample_line


def census(rows):
    """Direct set unions on unexpanded inputs. No clock or counter model."""
    require(rows and 0 < len(rows[0]) and all(
        len(row) == len(rows[0]) and set(row) <= set("-ABH") for row in rows),
        "Expected private offers of equal positive length")
    counts = [0]*4
    for slot in zip(*rows, strict=True):
        a = "A" in slot or "H" in slot
        b = "B" in slot or "H" in slot
        counts[3-a-2*b] += 1
    return tuple(counts)


def expand(masks, row):
    """The only work at a sender. Replace each offer by a fixed bit string."""
    templates = {"-": "0"*len(masks)}
    for x, accept in (("A", "AU"), ("B", "BU"), ("H", "ABU")):
        templates[x] = "".join("1" if b in accept else "0" for b in masks)
    return "".join(templates[x] for x in row)


@dataclass(frozen=True)
class Tally:
    n: int
    odd: bool

    def __post_init__(self):
        require(type(self.n) is int and 3 <= self.n <= MAX_BITS//2 and type(self.odd) is bool,
                "Invalid half width or parity")

    @property
    def d(self):
        return next(i for i in range(2, self.n) if gcd(self.n, i) == 1)

    @property
    def masks(self):
        n = self.n
        if self.odd:
            d = self.d
            return "AA"+"AU"*(d-1)+"AB"*(n-d)+"-"
        return "BAU"+"AB"*(n-2)+"-"

    @property
    def width(self):
        return 2*self.n+self.odd

    @property
    def alias(self):
        return self.n**2-(self.d if self.odd else self.n)

    @property
    def capacity(self):
        return min(self.alias-1, MAX_BITS//self.width)

    def credits(self, g):
        """Also usable at a collision. Keep transport and decoder limits separate."""
        require(type(g) is int and g >= 1 and g*self.width <= MAX_BITS, "TX length")
        return g*(self.width-1)+1, g*self.n+1

    def bills(self, bins):
        h, b, a, _ = bins
        n = self.n
        if self.odd:
            x, y = n*h+self.d*a, n*(h+a)+(n-1)*b
        else:
            x, y = (n-1)*h+a, n*(h+b)+(n-1)*a
        return x+y, y

    def unpack(self, g, c, y):
        """Use signed arithmetic. Validate against the two prices before accepting."""
        require(0 <= g < self.alias and 0 <= y <= c, "Out of range")
        x, n = c-y, self.n
        if self.odd:
            both_b = pow(n-self.d, -1, self.alias)*(x-n*y) % self.alias
            a = (n*y-x-n*(n-1)*both_b)//self.alias
            b = n*(both_b+a)-y
            h = both_b-b
        else:
            a = (n*x+(n-1)*y) % self.alias
            h = (x-a)//(n-1)
            b = (y+a)//n-h-a
        result = h, b, a, g-h-b-a
        require(min(result) >= 0 and self.bills(result) == (c, y), "Impossible bins")
        return result

    def read(self, g, c, e, *, tolerance=1):
        left, right = self.credits(g)
        require(tolerance in (0, 1) and c >= 4 and e >= 8 and
                c % 4 <= tolerance and e % 8 <= tolerance, "Off-grid fall")
        return self.unpack(g, left-c//4, right-e//8)

    def stops(self, bins):
        left, right = self.credits(sum(bins))
        c, e = self.bills(bins)
        return 4*(left-c), 8*(right-e)

    def deadline(self, g):
        left, right = self.credits(g)
        return max(4*left, 8*right)


def predict(layout, g, words, lags):
    require(all(len(w) == g*layout.width for w in words), "TX word lengths")
    return sample_line.predict(words, lags, (4, 8), layout.credits(g), layout.deadline(g))
