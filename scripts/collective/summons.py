"""Singleton invitations with optional checks.

Price each usable bit plus one stop and one retirement per row. A letter is
one of the u high bits of a publication. Zero is the wildcard. Use the
largest layer in a product of stars and make every row as even as possible.
"""

from dataclasses import dataclass
from functools import cache
from itertools import combinations, islice, product
from math import prod

from streaming_wire_cases import require

from .dispatch import Gate, width
from .standings import natural


def counts(widths):
    """Number of signatures of each rank, in ascending order."""
    layer = [1]
    for u in widths:
        require(natural(u) and u > 0, "Positive row widths required")
        layer = [1]+[a+u*b for a, b in zip(layer[1:]+[0], layer, strict=True)]
    return tuple(layer)


@dataclass(frozen=True)
class Alphabet:
    widths: tuple
    rank: int

    def __post_init__(self):
        require(type(self.widths) is tuple and natural(self.rank) and
                self.rank <= len(self.widths) and all(natural(u) and u > 0 for u in self.widths),
                "Invalid signature space")

    @property
    def capacity(self):
        return counts(self.widths)[self.rank]

    @property
    def slots(self):
        return sum(self.widths)+2*len(self.widths)

    def layer(self):
        """Stream only the requested signatures. Leave room for unused names."""
        for positions in combinations(range(len(self.widths)), self.rank):
            for values in product(*(range(1, self.widths[i]+1) for i in positions)):
                out = [0]*len(self.widths)
                for i, v in zip(positions, values, strict=True):
                    out[i] = v
                yield tuple(out)

    def names(self, n):
        require(natural(n) and n <= self.capacity, "Insufficient signatures")
        return tuple(islice(self.layer(), n))

    def publication(self, name=None):
        """None invites everyone. For a singleton never light a wildcard."""
        if name is None:
            return tuple((1 << u)-1 for u in self.widths)
        require(len(name) == len(self.widths) and
                all(natural(v) and v <= u for v, u in zip(name, self.widths, strict=True))
                and sum(bool(v) for v in name) == self.rank, "Invalid signature")
        return tuple(1 << (v-1) if v else 0 for v in name)

    def invite(self, names, signals):
        masks = tuple(self.publication(name) for name in names)
        require(len(set(masks)) == len(masks), "Duplicate signatures")
        return tuple(Gate(u, signal, tuple(m[j] or None for m in masks))
                     for j, (u, signal) in enumerate(zip(self.widths, signals, strict=True)))


@cache
def best(slots, optional=True):
    require(natural(slots) and type(optional) is bool, "Invalid slot budget")
    result = Alphabet((), 0)
    for k in range(1, slots//3+1):
        lo, more = divmod(slots-2*k, k)
        widths = (lo,)*(k-more)+(lo+1,)*more
        sizes = counts(widths)
        rank = sizes.index(max(sizes)) if optional else k
        if sizes[rank] > result.capacity:
            result = Alphabet(widths, rank)
    return result


@cache
def shortest(n, optional=True):
    require(natural(n) and type(optional) is bool, "Invalid invitation size")
    # One mandatory row can always fit n. Repeated binary digits usually fit sooner.
    for slots in range(4*max(1, n.bit_length())+1):
        a = best(slots, optional)
        if a.capacity >= n:
            return a
    raise AssertionError("Missing binary fallback")


def price(n, m, s, alphabet):
    """Static traffic, boot and service window for a last-job query."""
    require(all(natural(x) and x for x in (n, m, s)) and alphabet.capacity >= n,
            "Invalid price dimensions")
    length = 1+alphabet.slots+(m-1)*(width(n, s, False)+1)+width(n, s, True)+1
    ports = n+m+len(alphabet.widths)+1
    wall = 28*length+1863
    return dict(n=n, m=m, s=s, invitations=alphabet.slots, widths=alphabet.widths,
                rank=alphabet.rank, names=alphabet.capacity, mandatory=prod(alphabet.widths),
                active=length, ports=ports, chips=3*ports+6, wall=wall,
                edges=(4*ports+9)*wall-(ports+3)*736,
                fixed=n*m*s, public=6*wall, margin=n*m*s-6*wall)
