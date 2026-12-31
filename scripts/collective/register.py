"""Compile a table selected by the union of private request sets.

A column -1 is always low. Any other column is low when the supplied
items hit that mask, so 0 is always high. The symbols drive the crossed
guards as b,b,b,0. Lengths can exceed a hardware packet.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .charges import Effect, measure
from .unanimity import ID, compile_pair, compose, difference, invert


MERGE = (0, 1, 2, 3, 0)
QUIET = Effect(ID)


def universe(rows):
    n = len(rows)
    require(n > 0 and n & (n-1) == 0, "Expected one row per subset")
    return n-1


@dataclass(frozen=True)
class Program:
    items: int  # Bitmap of all items.
    columns: tuple = ()
    c: int = 0  # Common additions to the two fee vectors.
    e: int = 0
    merges: int = 0

    def __post_init__(self):
        require(type(self.items) is int and self.items >= 0 and
                self.items & (self.items+1) == 0, "Expected full item mask")
        require(all(type(m) is int and -1 <= m <= self.items for m in self.columns),
                "Unknown column")

    def then(self, other):
        require(self.items == other.items, "Mismatched domains")
        return Program(self.items, self.columns+other.columns, self.c+other.c,
                       self.e+other.e, self.merges+other.merges)

    def word(self, supplied):
        require(type(supplied) is int and 0 <= supplied <= self.items, "Unknown item")
        return "".join("0" if m == -1 or m & supplied else "1" for m in self.columns)

    def effect(self, supplied):
        return measure(self.word(supplied)).add(-self.c, -self.e)


def _select(items, mask, low, high, *, merges=0):
    """Use an ordered pair of words. A hit selects the low branch."""
    block = compile_pair(low, high)
    _, c, e = block.baseline(low, high)
    columns = tuple(-1 if b == "0" else 0 if a == "1" else mask
                    for a, b in zip(block.low, block.high, strict=True))
    return Program(items, columns, c, e, merges)


def after(actual, goal):
    """Index the correction by the current output, not the initial state."""
    prior = invert(actual.f)

    def residual(a, b):
        return compose(prior, difference(b, a))

    return Effect(compose(prior, goal.f), residual(actual.c, goal.c), residual(actual.e, goal.e))


def equal_totals(rows):
    """Compile permutations with any fees and a common E sum.

    The next adjustment is active exactly on the subsets of x. On all
    earlier rows some outside item forces the identity. The first,
    unconditional instruction supplies the common E sum.
    """
    full = universe(rows)
    for row in rows:
        row.check()
        require(set(row.f) == set(ID), "Expected a reversible layer")
        require(sum(row.e) == sum(rows[full].e), "Unequal E totals")
    program = _select(full, 0, rows[full], rows[full])
    current = [rows[full]]*len(rows)
    for x in reversed(range(full)):
        adjust = after(current[x], rows[x])
        if adjust == QUIET:
            continue
        program = program.then(_select(full, full ^ x, QUIET, adjust))
        y = x
        while True:
            current[y] = current[y].then(adjust)
            if y == 0:
                break
            y = (y-1) & x
    require(tuple(current) == tuple(rows), "Incorrect row order")
    return program


def from_totals(rows, witness):
    """Use any reversible program with the requested relative E sums."""
    require(universe(rows) == witness.items, "Mismatched domains")
    before = []
    for x, row in enumerate(rows):
        row.check()
        require(set(row.f) == set(ID), "Expected reversible outputs")
        w = witness.effect(x)
        move = compose(row.f, invert(w.f))
        before.append(Effect(move, difference(row.c, compose(move, w.c)),
                             difference(row.e, compose(move, w.e))))
    return equal_totals(before).then(witness)


@dataclass(frozen=True)
class Row:
    """Four inputs in positions 0 to 3. Output 4 is also available."""
    f: tuple
    c: tuple = (0,)*4
    e: tuple = (0,)*4

    def __post_init__(self):
        for v in (self.f, self.c, self.e):
            require(type(v) is tuple and len(v) == 4 and all(type(i) is int for i in v),
                    "Expected four integers")
        require(set(self.f) <= set(ID), "Unknown output")

    @property
    def loss(self):
        return 4-len(set(self.f))


def split(row, depth):
    """Return depth+1 permutations interleaved with the same fixed merge."""
    require(type(depth) is int and row.loss <= depth <= 3, "Wrong merge count")
    f = row.f
    if depth == 0:
        return (f+(min(set(ID)-set(f)),),)
    src = min(set(ID)-set(f))
    i = next((i for i in range(4) if f[i] in f[:i]), None)
    if i is None:
        # All inputs must stay live. The extra output carries no input.
        dst, g = f[0], f
    else:
        dst, g = f[i], f[:i]+(src,)+f[i+1:]
    prior = split(Row(g), depth-1)
    # Rename the particular pair to 4 -> 0, then restore their names.
    undo = (dst, *sorted(set(ID)-{src, dst}), src)
    return (*prior[:-1], compose(prior[-1], invert(undo)), undo)


def four(rows):
    """Any table, using as many merges as its largest rank loss.

    The fifth input of the first layer absorbs exactly the surplus E fee.
    Only the first four inputs have a price and output contract.
    """
    full = universe(rows)
    require(all(isinstance(row, Row) for row in rows), "Expected four-input rows")
    depth = max(row.loss for row in rows)
    layers = [split(row, depth) for row in rows]
    result = equal_totals([Effect(p[0], r.c+(0,), r.e+(-sum(r.e),))
                           for r, p in zip(rows, layers, strict=True)])
    if depth:
        step = _select(full, 0, Effect(MERGE), Effect(MERGE), merges=1)
        for index in range(1, depth+1):
            result = result.then(step).then(equal_totals([Effect(p[index]) for p in layers]))
    return result
