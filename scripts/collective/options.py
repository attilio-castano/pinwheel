"""Find a common window and an implementation for each required operation.

Each private cell is a waiver (-1) or a two-bit set of acceptable options.
If anybody waives the item, either implementation is a valid answer.
No input-dependent host traffic is needed after preparing the offers.
"""
from dataclasses import dataclass
from random import Random

from streaming_wire_cases import require

from .programs import binary

WAIVE = -1
TARGET = 347
EARLY = 19


def legal(cell, a):
    """Check the proposed implementation against the original ballots."""
    return WAIVE in cell or all(mask & (1 << a) for mask in cell)


def grants(cell, a):
    return all(mask != WAIVE and mask & (1 << a) for mask in cell)


def send(rows):
    """Compile just one owner's input. Emit all fast lanes, then slow lanes."""
    def fast(col):
        return binary(bit for mask in col for bit in (mask != WAIVE and mask & 1, mask != WAIVE))+"00"

    def slow(col):
        return binary(mask != WAIVE and mask & 2 for mask in col)+"0"

    cols = tuple(zip(*rows, strict=True))
    return tuple(f(col) for f in (fast, slow) for col in cols)


@dataclass(frozen=True)
class Program:
    offers: tuple[tuple[tuple[int, ...], ...], ...]

    def __post_init__(self):
        require(self.owners and self.n and self.k, "Empty options problem")
        for rows in self.offers:
            require(len(rows) == self.n and all(len(row) == self.k for row in rows),
                    "Private table dimensions")
            require(all(type(v) is int and WAIVE <= v < 4 for row in rows for v in row),
                    "Expected waiver or two-bit mask")

    @property
    def k(self):
        return len(self.offers[0][0])

    @property
    def n(self):
        return len(self.offers[0])

    @property
    def owners(self):
        return len(self.offers)

    @property
    def lanes(self):
        return self.k*self.owners

    @property
    def copies(self):
        return (self.k+2)//3

    def cells(self, j):
        return tuple(zip(*(rows[j] for rows in self.offers), strict=True))

    def answers(self):
        return tuple(j for j in range(self.n)
                     if all(any(legal(cell, a) for a in (0, 1)) for cell in self.cells(j)))

    def check(self, j, word):
        return len(word) == self.k and all(a in "01" and legal(cell, int(a))
                                           for a, cell in zip(word, self.cells(j), strict=True))

    def transmit(self):
        packets = [send(rows) for rows in self.offers]
        return tuple(bits for start in (0, self.k) for owner in packets
                     for bits in owner[start:start+self.k])

    def history(self):
        """Ideal guard events on each pass. Check the first success independently."""
        found = False
        steps = []
        for j in range(self.n):
            row = self.cells(j)
            yes = tuple(grants(cell, a) for a in (0, 1) for cell in row)
            reached = tuple(found or yes[b] or yes[self.k+b] for b in range(self.k))
            block = tuple(not seen and WAIVE not in cell for seen, cell in zip(reached, row, strict=True))
            steps.append((found, yes, reached, block))
            found = not any(block)
        # Final blank samples state, inhibits the next groups and never grants.
        steps.append((found, (False,)*(2*self.k), (found,)*self.k, (False,)*self.k))
        first = next(iter(self.answers()), self.n)
        require(all(flag == (first < j) for j, (flag, *_) in enumerate(steps)), "Feedback law")
        return tuple(steps)


def example(*, win=False, earlier=False):
    """Each private table alone admits every window. Conflicts are joint."""
    rng = Random(2277)
    choices = ((1, 1), (2, 2), (1, 3), (3, 2), (2, 3), (3, 1),
               (3, 3), (WAIVE, 1), (2, WAIVE), (WAIVE, WAIVE))
    data = [[], []]
    for j in range(512):
        row = [rng.choice(choices) for _ in range(8)]
        for b in rng.sample(range(8), rng.randint(1, 4)):
            row[b] = rng.choice(((1, 2), (2, 1)))
        if j == TARGET:
            row = [(3, 3), (1, 3), (2, 2), (WAIVE, 2), (3, 2), (3 if win else 2, 1),
                   (2, WAIVE), (1, 1)]
        elif j == EARLY:
            row = [(2, 3), (1, 1), (1, WAIVE if earlier else 2), (3, 3), (3, 1), (1, 3),
                   (1, WAIVE), (3, 2)]
        for i, part in enumerate(zip(*row, strict=True)):
            data[i].append(part)
    return Program(tuple(map(tuple, data)))


def singleton(*masks):
    return Program(tuple(((mask,),) for mask in masks))
