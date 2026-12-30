"""Compile a question on failure sets to a reusable passive code.

For small tables one can materialize every wire, combine words by minimum
and decode a full reduced sheet. prices() only counts the tests. For large
thresholds use threshold() without forming a truth table or any paths.
"""
from dataclasses import dataclass
from itertools import product
from math import comb

from streaming_wire_cases import require


def bits(x):
    require(type(x) is int and x >= 0, "Expected a nonnegative mask")
    while x:
        yield x & -x
        x &= x-1


def covered(family, live):
    """Rows that still matter among the given live rows."""
    keep = 0
    for support, _ in family:
        if not support & ~live:
            keep |= support
    return keep


def basis(masks):
    """Reduce a set of generators. Every label is new at its own support."""
    result = []
    for support in sorted(set(masks)):
        require(type(support) is int and support >= 0, "Expected row masks")
        private = support & ~covered(result, support)
        if private:
            result.append((support, private))
    return tuple(result)


def analyze(table):
    """Entry p holds the public answer when exactly the rows in mask p fail."""
    count = len(table)
    require(count > 0 and count & (count-1) == 0, "Expected one entry per failure set")
    result = []
    for support, answer in enumerate(table):
        remaining = support & ~covered(result, support)
        if any(table[support ^ i] != answer for i in bits(remaining)):
            result.append((support, remaining))
    return tuple(result)


def combine(*families):
    return basis(s for family in families for s, _ in family)


def realize(n, family):
    """One Boolean question realizing these supports. XOR cancels no first use."""
    return tuple(sum(not s & ~p for s, _ in family) % 2 for p in range(1 << n))


@dataclass(frozen=True)
class Prices:
    binary: int
    timed: int
    decoded_binary: int
    decoded_timed: int


def prices(family, k, m):
    require(k >= 2 and m >= 1, "Decoded width assumptions")
    active = 0
    extra = timed = 0
    for s, labels in family:
        active |= s
        paths = k**s.bit_count()
        extra += paths
        timed += paths*labels.bit_count()*m
    positions = active.bit_count()*k
    return Prices(extra+timed, timed, positions*(m+1), positions*m)


def hardest(n, k):
    """Quota of successes with maximal canonical cost in both models."""
    require(n >= 1 and k >= 2, "Nontrivial threshold")
    return n//(k+1)+1


def threshold(n, k, m, q):
    """Exact passive prices and serial bit counts for q required successes."""
    require(1 <= q <= n and k >= 2 and m >= 1, "Nontrivial threshold")
    r = n-q+1
    paths = comb(n, r)*k**r
    cells = n*k
    live = (1+2**m)**k-1
    nonzero = sum(comb(n, i)*live**i for i in range(r, n+1))
    return Prices(paths*(1+m*r), paths*m*r, cells*(1+m), cells*m), nonzero.bit_length()


@dataclass(frozen=True)
class Wire:
    """An unmarked path or an approval stacked on a path. Masks use sheet bit order."""
    path: int
    grant: int

    def read(self, sheet):
        if self.path & ~sheet:
            return 0
        return 1+int(bool(self.grant & sheet))


@dataclass(frozen=True)
class Layout:
    """Fields of m+1 bits, demand first, at position (row*k+column)*(m+1)."""
    n: int
    k: int
    m: int

    def __post_init__(self):
        require(min(self.n, self.k, self.m) > 0, "Empty sheet")

    def pack(self, rows):
        """Use the offers convention. -1 is a waiver. 0 is a demand with no grants."""
        require(len(rows) == self.n and all(len(row) == self.k for row in rows), "Sheet shape")
        out = 0
        for i, row in enumerate(rows):
            for j, cell in enumerate(row):
                require(type(cell) is int and -1 <= cell < 1 << self.m, "Invalid mask")
                if cell >= 0:
                    out |= (1+2*cell) << self.offset(i, j)
        return out

    def offset(self, i, j):
        return (i*self.k+j)*(1+self.m)

    def failure(self, sheet):
        grant = (1 << (self.m+1))-2
        return sum(1 << i for i in range(self.n)
                   if any((sheet >> self.offset(i, b)) & (grant+1) == 1 for b in range(self.k)))

    def trim(self, family, sheet):
        width = (1+self.m)*self.k
        rows = tuple(((1 << width)-1) << (width*i) for i in range(self.n))
        live = sum(1 << i for i, row in enumerate(rows) if row & sheet)
        keep = covered(family, live)
        return sheet & sum(row for i, row in enumerate(rows) if keep & (1 << i))

    def wires(self, family, *, timed):
        """Lazy output. In binary mode direct marked tests still include the path."""
        for support, private in family:
            require(support < 1 << self.n, "Support outside sheet")
            rows = [b.bit_length()-1 for b in bits(support)]
            for demand in product(range(self.k), repeat=len(rows)):
                starts = [self.offset(i, b) for i, b in zip(rows, demand, strict=True)]
                path = sum(1 << start for start in starts)
                if not timed:
                    yield Wire(path, 0)
                for i, start in zip(rows, starts, strict=True):
                    if private & (1 << i):
                        for a in range(self.m):
                            grant = 2 << (start+a)
                            yield Wire(path, grant) if timed else Wire(path | grant, 0)


def read(wires, sheet):
    return tuple(wire.read(sheet) for wire in wires)


def decode(wires, word):
    sheet = 0
    for wire, level in zip(wires, word, strict=True):
        require(0 <= level <= 1+bool(wire.grant), "Illegal wire level")
        if level:
            sheet |= wire.path
        if level == 2:
            sheet |= wire.grant
    return sheet
