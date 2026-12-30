"""Select one of two weighted state updates by unanimous agreement.

Each participant sends L for 0 and H for 1. The wires implement AND
bit by bit. L meets H to L even when the two operations have unrelated
state maps. See PinwheelWitness.Choice for the existence theorem. This
implementation uses a different, shorter redistribution algorithm.
"""
from dataclasses import dataclass
from functools import cache
from itertools import permutations

from streaming_wire_cases import require
from . import charges, feedback
from .charges import Effect, IDENTITY as ID

# Representatives for all cycle types except the identity. Both words
# permute all states, and their aggregate bills agree on each guard.
REPRESENTATIVES = (
    (45, 0x23622222237, 0x123622362237),  # 2+1+1+1
    (72, 0x11111118f11111118f, 0x91111118f91111118f),  # 2+2+1
    (36, 0x11111118f, 0x91111118f),  # 3+1+1
    (50, 0x46e222222237, 0x246e222362237),  # 3+2
    (47, 0x8e222222237, 0x48e222362237),  # 4+1
    (71, 0x888888c711111118f, 0x4888888c791111118f),  # 5
)

# The first three checked pairs from Pinwheel.Collective.ChoiceWords.
PLUS = (95, 0x62362222223622222237f037, 0x72362236223622362237f037)
MINUS = (82, 0x1b80223788888888ddbb7, 0x1ba622378888d888ddbb7)
LOSE = (51, 0x262222223711f, 0x662236223711f)


def compose(f, g):
    """Execute f, then g, in order on the wire."""
    return tuple(g[i] for i in f)


def invert(f):
    require(set(f) == set(ID), "Expected a permutation")
    return tuple(f.index(i) for i in ID)


def difference(first, second):
    return tuple(i-j for i, j in zip(first, second, strict=True))


@dataclass(frozen=True)
class Block:
    low: str
    high: str
    left: Effect
    right: Effect

    def then(self, other):
        return Block(self.low+other.low, self.high+other.high,
                     self.left.then(other.left), self.right.then(other.right))

    def repeat(self, count):
        require(self.left.f == self.right.f == ID and type(count) is int and count >= 0,
                "Only repeat identity updates here")

        def scale(row):
            return tuple(count*i for i in row)

        def times(effect):
            return Effect(ID, scale(effect.c), scale(effect.e))

        return Block(self.low*count, self.high*count, times(self.left), times(self.right))

    def check(self):
        require(len(self.low) == len(self.high) and
                all(l <= h for l, h in zip(self.low, self.high)), "Unordered words")
        require(self.left == charges.measure(self.low) and self.right == charges.measure(self.high),
                "Composed and raw effects differ")

    def baseline(self, lo, hi):
        """Check both effects and recover the common additive cost."""
        c = self.left.c[0]-lo.c[0]
        e = self.left.e[0]-lo.e[0]
        require(self.left == lo.add(c, e) and self.right == hi.add(c, e), "Incorrect charges")
        return len(self.low), c, e

    def residual(self, lo, hi):
        """The difference in charges that the selector must still compute."""
        def fee(x, y, a, b):
            return difference(difference(y, x), difference(b, a))
        return (fee(lo.c, hi.c, self.left.c, self.right.c),
                fee(lo.e, hi.e, self.left.e, self.right.e))


@cache
def raw(low, high):
    block = Block(low, high, charges.measure(low), charges.measure(high))
    require(len(low) == len(high) and all(l <= h for l, h in zip(low, high)), "Unordered words")
    return block


def literal(data):
    n, low, high = data
    return raw(format(low, f"0{n}b"), format(high, f"0{n}b"))


def common(p):
    w = "" if p == ID else charges.book()[p]
    return raw(w, w)


def prices(c, e):
    """Supply a common bill, up to a state-independent offset on each guard."""
    def normalize(row):
        return tuple(v-min(row) for v in row)

    x, y = normalize(c), normalize(e)
    a, b = max(x), max(y)
    w = charges.stack(x, y, a, b)
    cost = Effect(ID, x, y).add(30*a+35*b, 16*a+18*b)
    return Block(w, w, cost, cost)


@cache
def relatives():
    """Conjugate six representatives by a common suffix. The relative
    permutation maps an output of L to the corresponding output of H.
    """
    choices = {ID: common(ID)}
    for data in REPRESENTATIVES:
        example = literal(data)
        for p in permutations(ID):
            block = example.then(common(p))
            r = compose(invert(block.left.f), block.right.f)
            if r not in choices or len(block.low) < len(choices[r].low):
                choices[r] = block
    require(len(choices) == 120, "Missing relative permutation")
    return choices


def reversible(f, g):
    last = relatives()[compose(invert(f), g)]
    first = common(compose(f, invert(last.left.f)))
    return first.then(last)


def lower(f):
    """H makes five complete turns. Use the last tick of L to rotate."""
    if f == ID:
        return common(ID)
    before = tuple((i-1) % 5 for i in f)
    return raw(charges.book()[before]+"1", "1"*25)


def upper(g):
    if g == ID:
        return common(ID)
    return raw(feedback.QUIET, feedback.library()[g])


@cache
def turn():
    """Insert a full relative cycle. Each branch has the same totals."""
    t = raw("11", "11").then(literal(REPRESENTATIVES[-1]))
    require(t.left.f == ID and t.right.f == (3, 4, 0, 1, 2), "Expected five-cycle")
    return t


def integrate(row):
    """Solve p[rotation(i)] - p[i] = row[i] by summing around the cycle."""
    require(sum(row) == 0, "Cost cannot be redistributed")
    rotation = turn().right.f
    values = [0]*5
    i = 0
    for _ in range(4):
        values[rotation[i]] = values[i]+row[i]
        i = rotation[i]
    return tuple(values)


def skeleton(lo, hi):
    """Pay the totals, leaving only zero-sum differences."""
    t = turn()
    f, g = tuple(lo.f), compose(invert(t.right.f), hi.f)
    if len(set(f)) == len(set(g)) == 5:
        last = reversible(f, g)
        dc, de = map(sum, t.then(last).residual(lo, hi))
        require(de <= 0, "Unanimity cannot increase total E when both maps are permutations")
        pumps = literal(PLUS if dc >= 0 else MINUS).repeat(abs(dc))
        return pumps.then(literal(LOSE).repeat(-de)).then(t), last

    # Run the merging operation first. One state now has multiplicities
    # 0 and 1, so one shared entry can alter either aggregate by any amount.
    if len(set(f)) < 5:
        first, last, missing, sign = lower(f), upper(g), min(set(ID)-set(f)), 1
    else:
        first, last, missing, sign = upper(g), lower(f), min(set(ID)-set(g)), -1
    c, e = map(sum, t.then(first).then(last).residual(lo, hi))

    def missing_entry(k):
        return tuple(sign*k if i == missing else 0 for i in ID)
    return t, first.then(prices(missing_entry(c), missing_entry(e))).then(last)


def compile_pair(lo, hi):
    """Realize both effects with one common additive cost per guard.

    This returns the unbounded recurrence word. The caller must still
    budget startup, TX length, match credits, readout and drain.
    """
    lo.check()
    hi.check()
    if lo == hi:
        w = charges.economical(lo)
        output = raw(w, w)
    else:
        first, last = skeleton(lo, hi)
        c, e = first.then(last).residual(lo, hi)
        delta = prices(integrate(c), integrate(e))
        step = first.then(delta).then(last)
        prefix = prices(difference(lo.c, step.left.c), difference(lo.e, step.left.e))
        output = prefix.then(step)
    output.baseline(lo, hi)
    return output


def cover(triples):
    """Enclose all required baselines using the three slack coordinates."""
    require(triples, "Empty program library")
    slacks = [charges.slacks(*triple) for triple in triples]
    u, v, w = (max(column)+margin for column, margin in zip(zip(*slacks), (12, 22, 2)))
    v += (u+v) % 2
    e = (u+v+8*w)//2
    return 3*e+u, 2*e-w, e


def pad(block, lo, hi, envelope):
    """Add identity symbols after either result to reach a shared budget."""
    n, a, b = difference(envelope, block.baseline(lo, hi))
    w = charges.fill(n, a, b)
    cost = Effect(ID).add(a, b)
    output = block.then(Block(w, w, cost, cost))
    require(output.baseline(lo, hi) == envelope, "Unequal program cost")
    return output


# One envelope for *every* admissible pair of maps with binary charges.
# See docs/research/collective-choice.md and ChoiceBudget.lean.
BINARY = (26500, 15480, 8180)


def binary(lo, hi):
    """Compile one instruction even before knowing its neighbors."""
    for spec in (lo, hi):
        spec.check()
        require(set(spec.c) | set(spec.e) <= {0, 1}, "Expected binary charges")
    return pad(compile_pair(lo, hi), lo, hi, BINARY)


def align(specs):
    """Pad a finite library to common length and bills. For every
    chosen request, one participant sending L is enough to select L.
    """
    rows = [(compile_pair(lo, hi), lo, hi) for lo, hi in specs]
    triples = [block.baseline(lo, hi) for block, lo, hi in rows]
    envelope = cover(triples)
    return envelope, tuple(pad(*row, envelope) for row in rows)
