"""Registers whose bits are the right to speak again. See FlowSchedule.lean.

A site is a data bit, complement, row or (output bit, column) cell.
Addresses and bit numbers are little-endian. The only table-specific
instruction at a cell is its private B listening mask, one bit per row.
"""

from dataclasses import dataclass

from streaming_wire_cases import require

from .flow import A, B, BOTH, Release, Slot, Vote, natural, schedule


def mask(n):
    return (1 << n)-1


def rows(n):
    """Lexicographic order on low bit, next, ..., high bit."""
    for k in range(1 << n):
        yield int(f"{k:0{n}b}"[::-1], 2)


def validate(n, values):
    require(len(values) == 1 << n and all(natural(x) and x.bit_length() <= n for x in values),
            "Need one n-bit result per input")


def load(n, sites, x):
    require(natural(x) and x.bit_length() <= n, "Invalid initial register")
    return Slot(a=Vote(mask(sites), mask(n) ^ x))


def probe(n, i):
    require(natural(i) and i < n, "Unknown bit")
    return Slot(a=Vote(1 << i), sample=A)


@dataclass(frozen=True)
class Layout:
    n: int
    k: int   # number of row bits

    def __post_init__(self):
        require(natural(self.n) and self.n and natural(self.k) and self.k <= self.n,
                "Invalid split")

    @property
    def rows(self):
        return 1 << self.k

    @property
    def columns(self):
        return 1 << (self.n-self.k)

    @property
    def cells(self):
        return 2*self.n+self.rows  # first output column site

    @property
    def sites(self):
        return self.cells+self.n*self.columns

    @property
    def slots(self):
        return 3*self.n+self.rows+1  # one table, excluding load and probe

    def cell(self, bit, col):
        return self.cells+bit*self.columns+col

    def coordinate(self, x, i):
        """Site and zero-based slot for editing f(x)[i] within a table."""
        require(natural(x) and x.bit_length() <= self.n and natural(i) and i < self.n,
                "Invalid entry")
        return self.cell(i, x >> self.k), 2*self.n+(x % self.rows)

    def comparisons(self):
        """Keep exactly one row and one column per output. May run on A or B."""
        n, k = self.n, self.k
        for high in (True, False):
            for i in range(n):
                speaker = i if high else n+i
                listeners = (1 << (n+i)) if high else 0
                if i < k:
                    for r in range(self.rows):
                        if r >> i & 1 != high:
                            listeners |= 1 << (2*n+r)
                else:
                    for c in range(self.columns):
                        if c >> (i-k) & 1 != high:
                            for j in range(n):
                                listeners |= 1 << self.cell(j, c)
                yield Vote(1 << speaker, listeners)

    def table(self, values, *, preserve=False):
        """With preserve=True the result is x & f(x). Helpers are reused either way."""
        validate(self.n, values)
        for vote in self.comparisons():
            yield Slot(b=vote)
        for r in range(self.rows):
            listeners = 0
            for c in range(self.columns):
                y = values[c*self.rows+r]
                for i in range(self.n):
                    if y >> i & 1:
                        listeners |= 1 << self.cell(i, c)
            yield Slot(b=Vote(1 << (2*self.n+r), listeners))
        if not preserve:
            yield Release(A)
        for i in range(self.n):
            yield Slot(a=Vote(mask(self.columns) << self.cell(i, 0), 1 << i))
        yield Release(B)

    def program(self, x, tables, i, *, fuse=True):
        """Only the final probe counts. Use policy '01' for the actual bit."""
        def instructions():
            yield load(self.n, self.sites, x)
            for values in tables:
                yield from self.table(values)
            yield probe(self.n, i)

        return schedule(self.sites, instructions(), fuse=fuse)


def one_hold(values):
    """Every map on two direct bits, using A only. See TwoBit.universal."""
    validate(2, values)
    for vote in Layout(2, 2).comparisons():
        yield Slot(a=vote)
    writes = (Vote(255, 3), Vote(1, 2), Vote(2, 1))
    for y in range(4):
        elsewhere = sum(1 << (4+x) for x, z in enumerate(values) if z != y)
        yield Slot(a=Vote(elsewhere), expire=BOTH)
        if y < 3:
            yield Slot(a=writes[y])


def small(x, tables, i):
    """The two-bit version uses eight sites, with no column sites."""
    def instructions():
        yield load(2, 8, x)
        for values in tables:
            yield from one_hold(values)
        yield probe(2, i)

    return schedule(8, instructions())
