"""Compile a five-state update and two independently priced outputs.

Every symbol reaches both guards as b,b,b,0. These words start in a
represented state. Installation, launch, the finite stream budgets and
terminal reads are separate. Charges include matches still in flight.
"""
from functools import cache
from typing import NamedTuple

from streaming_wire_cases import require

from .feedback import IDENTITY, PHASES, solve
from .ring import Ring

# Same integers as Pinwheel.Collective.Palette, indexed by five input bits.
C = (
    0x1c4401110231ff, 0x180381a698e06f, 0x1007034d31c0df, 0x60301bc46c7f,
    0xe069a6381bf, 0x11c0f0381bf, 0x1110231e008f6f, 0x2388e230180ff,
    0xd31e9a63c0f, 0x10301b1c46037f, 0x180d8f03edf, 0x1e001b1c01e047,
    0x220463c011edf, 0x1b7a63c4400047, 0x188d8de230180f, 0x234c6c6f80047,
    0x14c698f0301bb7, 0x1f6f8180d8f, 0x1e2301b8180d8f, 0x7c0e98fb7,
    0x14c698d31801bf, 0x98f0388c001bf, 0x1c0f11b8006037, 0x1c4698f00003b7,
    0x1c0df811c0f, 0x74c7db81f, 0x14c780388c00df, 0x11c4698d8df,
    0x10074c7db8000f, 0x76fc4698f, 0x111a63c0000edf, 0x11c46e2388f,
)
E = (
    0xc000011e00fe237, 0xc00008c703c47b7, 0x381b1f88d8f, 0xe0698fc0118f,
    0x447d31e23f, 0x88dc531c0c06037, 0x11bc0e0698c001f, 0x1100446fa62008f,
    0x11c4711b1c46037, 0x81c470231c46037, 0xe0698c07c46f, 0xc08e22237006037,
    0xa6204637118003f, 0xc0180d8e06c408f, 0x70301e0711c0f, 0xc0180d8e044446f,
    0xc46c781c0000d8f, 0xc000463c0e0698f, 0x1c08f81c0d8f, 0xf4c40118d310047,
    0x60301fc46e047, 0x8888d8e23003c0f, 0x38180d8c07e047, 0xe06036380222237,
    0x4c408c6e230007f, 0xe04634c60301c0f, 0x1c0d8d3111bf, 0xe2301c01111118f,
    0x4c40023c44088df, 0x60363811111bf, 0x80301b1c08888df, 0x1102222231b1c0f,
)
ZERO = (0,)*5


class Effect(NamedTuple):
    f: tuple
    c: tuple = ZERO
    e: tuple = ZERO

    def then(self, other):
        """The second bill is indexed by the first output."""
        return Effect(tuple(other.f[i] for i in self.f),
                      tuple(a+other.c[i] for i, a in zip(self.f, self.c, strict=True)),
                      tuple(b+other.e[i] for i, b in zip(self.f, self.e, strict=True)))

    def add(self, c, e):
        return Effect(self.f, tuple(c+x for x in self.c), tuple(e+x for x in self.e))

    def check(self):
        for row in self:
            require(len(row) == 5 and all(type(i) is int for i in row), "Expected five integers")
        require(all(i in IDENTITY for i in self.f), "Unknown state")


def measure(word):
    """Recompute all five answers and both bills at raw clock resolution."""
    require(set(word) <= {"0", "1"}, "Expected symbols 0 and 1")
    g = Ring(1)
    dest, left, right = [], [], []
    for start in PHASES:
        end, _, (c, e) = g.counted(word, start)
        require(end in PHASES, "Word left the five states")
        dest.append(PHASES.index(end))
        left.append(c)
        right.append(e)
    return Effect(tuple(dest), tuple(left), tuple(right))


def stack(c, e, a, b):
    """Add c and e to the common baseline (30a+35b,16a+18b)."""
    Effect(IDENTITY, c, e).check()

    def layers(row, limit, table, size):
        require(type(limit) is int and min(row) >= 0 and max(row) <= limit,
                "Charge outside declared interval")
        for i in range(limit):
            bits = sum((i < x) << j for j, x in enumerate(row))
            yield format(table[bits], f"0{size}b")

    return "".join(layers(c, a, C, 53)) + "".join(layers(e, b, E, 60))


@cache
def book():
    return solve("0"*24)


def weighted(op, a, b):
    """Uniform cost even when the map and the prices vary from one word to the next."""
    op.check()
    require(type(a) is int and type(b) is int and 0 <= min(op.c) <= max(op.c) <= a
            and 0 <= min(op.e) <= max(op.e) <= b, "Charge outside declared interval")
    last = book()[tuple(op.f)]
    raw = measure(last)
    c = tuple(16-u+v for u, v in zip(raw.c, op.c, strict=True))
    e = tuple(8-u+v for u, v in zip(raw.e, op.e, strict=True))
    return stack(c, e, 7+a, 4+b) + last


def economical(op):
    """Minimize both layer counts for this chosen suffix. Prices may be signed.

    Unlike weighted, this uses a known fixed operation. Do not silently
    substitute it into a stream with a prescribed length or shared baseline.
    """
    op.check()
    end = "" if tuple(op.f) == IDENTITY else book()[tuple(op.f)]
    raw = measure(end)

    def residual(row, target):
        need = tuple(t-x for x, t in zip(row, target, strict=True))
        return tuple(v-min(need) for v in need)

    c, e = residual(raw.c, op.c), residual(raw.e, op.e)
    return stack(c, e, max(c), max(e)) + end


# Prefix length, word, total length and two bills including entries and returns.
BASES = (
    (39, 0x703637c47f, 84, 46, 24),
    (43, 0x37f11edc47f, 88, 48, 25),
    (54, 0xede07e07c08f, 99, 55, 29),
    (53, 0x1c0d34c698c07f, 98, 55, 29),
)


def slacks(n, c, e):
    return n-3*e, 8*c-11*e-n, 2*e-c


def fill(n, c, e):
    """Realize a common triple inside the proven region, preserving all states."""
    require(all(type(i) is int for i in (n, c, e)), "Expected integer budget")
    s = slacks(n, c, e)
    require(s[0] >= 12 and s[1] >= 22 and s[2] >= 2, "Outside proven margins")
    k, bits, x, y, z = BASES[(n-3*e) % 2 + 2*(c % 2)]
    u, v, w = ((i-j)//2 for i, j in zip(s, slacks(x, y, z), strict=True))
    return (f"{bits:0{k}b}" + "11111"*u + "000000" + "000"*v + "11000000011111111"
            + "0001000" + "1000"*(6*w) + "111100010001111")
