"""Address one vehicle regardless of how it responds to a volunteer call.

Use 0 for a wildcard. Other entries are one-based, low bit first in the
Python mask. Switch exactly one bit to subscribe. The sets accepted by
its checked row are {primary} and {primary, extra}. Other rows retain
their original one-hot requirements or wait.
"""

from dataclasses import dataclass
from functools import cache
from itertools import product

from streaming_wire_cases import require

from .dispatch import Gate
from .standings import natural
from .summons import Alphabet, counts

SPACE = Alphabet((3,)*5, 4)


def bit(a):
    return (1 << (a-1)) if a else 0


def change(primary, alias):
    """Index of the additional high or None for a listener with no subscription."""
    if alias is None:
        return None
    diff = [j for j, (x, y) in enumerate(zip(primary, alias, strict=True)) if x != y]
    require(len(diff) == 1 and primary[diff[0]] and alias[diff[0]],
            "A voluntary letter must change just one existing requirement")
    return diff[0]


def grid(widths, x):
    return type(x) is tuple and len(x) == len(widths) and all(
        natural(a) and a <= u for a, u in zip(x, widths, strict=True))


@dataclass(frozen=True)
class Roster:
    """Primary signatures at any ranks and an optional one-letter alias for each."""
    widths: tuple
    entries: tuple  # pairs of (primary, alias or None)

    def __post_init__(self):
        require(type(self.widths) is tuple and type(self.entries) is tuple and
                all(natural(u) and u for u in self.widths), "Invalid roster")
        for x, y in self.entries:
            require(grid(self.widths, x) and (y is None or grid(self.widths, y)),
                    "Letter out of range")
            change(x, y)

    def tune(self, i, accept):
        require(type(accept) is bool and natural(i) and i < len(self.entries), "Invalid listener")
        x, y = self.entries[i]
        m = [bit(v) or None for v in x]
        if accept:
            j = change(x, y)
            require(j is not None, "Listener has no alias")
            m[j] |= bit(y[j])
        return tuple(m)

    def broadcast(self, publication, consent):
        require(type(publication) is tuple and len(publication) == len(self.widths) and
                type(consent) is tuple and len(consent) == len(self.entries), "Roster shape")
        rows = [self.tune(i, on) for i, on in enumerate(consent)]
        return tuple(Gate(u, word, tuple(r[j] for r in rows))
                     for j, (u, word) in enumerate(zip(self.widths, publication, strict=True)))

    def call(self, i):
        return tuple(map(bit, self.entries[i][0]))

    @property
    def grants(self):
        return tuple(i for i, (_, y) in enumerate(self.entries) if y is not None)

    @property
    def price(self):
        return sum(self.widths)+2*len(self.widths)


def centers():
    """45 disjoint radius-one balls in the five copies of the ternary four-cube.

    The two check rows are 0111 and 1012. Symbols in the published tests
    are shifted up by one, so the zero codeword is the all-ones call.
    """
    for a, b in product(range(3), repeat=2):
        y = (1+(-a-2*b) % 3, 1+(-a-b) % 3, 1+a, 1+b)
        for j in range(5):
            yield y[:j]+(0,)+y[j:]


def neighbors(y):
    for j, a in enumerate(y):
        if a:
            for b in range(1, 4):
                if a != b:
                    yield y[:j]+(b,)+y[j+1:]


@cache
def groups(g=5):
    """Keep one unicast for each non-center. The first five centers share a pulse."""
    require(natural(g) and g <= 45, "Too many groups")
    omitted = tuple(centers())[:g]
    owners = {x: y for y in omitted for x in neighbors(y)}
    return Roster(SPACE.widths, tuple((x, owners.get(x)) for x in SPACE.layer() if x not in omitted))


def parts(widths, sizes):
    """One part for each possible position of the single mismatch.
    A publication with no high forces every subscriber to wait on that row.
    """
    require(grid(widths, sizes), "Invalid publication")
    for i, (u, s) in enumerate(zip(widths, sizes, strict=True)):
        if not 0 < s < u:
            continue
        js = [j for j, v in enumerate(sizes) if j != i and v]
        rest = tuple(sizes[j] for j in js)
        yield i, u-s, rest


def layer_prices(widths, sizes):
    """Lower and upper bounds for one-hot tests with one private extra.

    A common rank suffices for simultaneous operation. Maximizing the
    parts separately only gives an upper bound. A lower-rank listener's
    alternate can hear an ordinary call intended for a higher-rank name.
    """
    layers = [0]*max(1, len(widths))
    upper = 0
    for _, d, rest in parts(widths, sizes):
        sizes_by_rank = counts(rest)
        upper += d*max(sizes_by_rank)
        for j, count in enumerate(sizes_by_rank):
            layers[j] += d*count
    return tuple(layers), upper


def boundary(widths, sizes):
    return max(layer_prices(widths, sizes)[0])


def willing(widths, sizes):
    rows = []
    layers, _ = layer_prices(widths, sizes)
    rank = layers.index(max(layers))
    for i, d, rest in parts(widths, sizes):
        a = Alphabet(rest, rank)
        js = [j for j, v in enumerate(sizes) if j != i and v]
        for y in a.layer():
            x = [0]*len(widths)
            for j, b in zip(js, y, strict=True):
                x[j] = b
            x[i] = 1
            target = tuple(x)
            for b in range(sizes[i]+1, sizes[i]+1+d):
                x[i] = b
                rows.append((tuple(x), target))
    return Roster(widths, tuple(rows)), tuple((1 << s)-1 for s in sizes)
