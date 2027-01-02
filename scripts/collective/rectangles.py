"""Use two winning words to address a static table of checkpoint listeners.

The compiler consumes label predicates as bit sets. A publisher sees its
own label and a fixed list of columns. Changing a label never requires a
change of the listener tests, readout groups or policy. This laboratory
front end enumerates the input alphabet, up to 256 labels.
"""

from dataclasses import dataclass
from math import comb
from typing import NamedTuple

from streaming_wire_cases import require

from .checkpoints import Panel, Poll, rules
from .standings import Contest, Provider, natural


def labels(b):
    require(natural(b) and 0 < b <= 8, "Expected one to eight label bits")
    return 1 << b


def where(n, test):
    return sum(1 << x for x in range(n) if test(x))


def request(columns, target):
    """Exact OR cover by columns entirely contained in the requested set."""
    mask = supplied = 0
    for i, col in enumerate(columns):
        if col and not col & ~target:
            mask |= 1 << i
            supplied |= col
    require(supplied == target, "Question outside this alphabet")
    return mask


def code(columns, x):
    return sum((v >> x & 1) << i for i, v in enumerate(columns))


class Box(NamedTuple):
    left: int
    right: int


class Group(NamedTuple):
    early: tuple
    late: tuple = ()
    both: bool = False

    def boxes(self):
        return self.early+self.late

    def row(self, x):
        """Exact truth table, evaluated for all right labels at once."""
        def accept(bank):
            value = 0
            for left, right in bank:
                if (left >> x) & 1:
                    value |= right
            return value
        a = accept(self.early)
        return a & accept(self.late) if self.both else a


@dataclass(frozen=True)
class Program:
    bits: int
    columns: tuple
    groups: tuple
    second: tuple | None = None

    def __post_init__(self):
        n = labels(self.bits)
        for columns in (self.columns, self.right):
            require(type(columns) is tuple and all(natural(c) and c.bit_length() <= n
                    for c in columns), "Invalid membership column")
        require(len(self.columns) == len(self.right), "Publisher widths differ")
        require(type(self.groups) is tuple and all(isinstance(g, Group) and
                type(g.both) is bool and type(g.early) is tuple and type(g.late) is tuple and
                (g.both or not g.late) and all(isinstance(r, Box) for r in g.boxes())
                for g in self.groups), "Invalid groups")
        for r in self.boxes:
            require(all(natural(c) and c.bit_length() <= n for c in r), "Invalid rectangle")
        self.install()  # fail at construction on inexpressible questions

    @property
    def right(self):
        return self.columns if self.second is None else self.second

    @property
    def width(self):
        return len(self.columns)+2  # priority and stop

    @property
    def boxes(self):
        return tuple(r for g in self.groups for r in g.boxes())

    def install(self):
        listeners = []
        polls = []
        for g in self.groups:
            a, b = len(g.early), len(g.late)
            start = len(listeners)
            polls.append(Poll(((1 << a)-1) << start, ((1 << b)-1) << (start+a),
                              3 if g.both else 1))
            for r in g.boxes():
                tests = request(self.columns, r.left), request(self.right, r.right)
                listeners.append(rules(self.width, tests, "00"))
        return tuple(listeners), tuple(polls)

    def publish(self, x, first):
        require(natural(x) and x < labels(self.bits) and type(first) is bool, "Unknown label")
        data = code(self.columns if first else self.right, x)
        return (int(first) << (self.width-1)) | (data << 1)

    def panel(self, x, y, more=()):
        ps = (Provider(self.publish(x, True)), Provider(self.publish(y, False)))
        ps += tuple(Provider(self.publish(z, False), enabled) for z, enabled in more)
        qs, polls = self.install()
        return Panel(Contest(self.width, 2, ps, qs), polls)

    def row(self, x):
        v = 0
        for g in self.groups:
            v ^= g.row(x)
        return v


def inequality(b, serial=False):
    n = labels(b)
    all_labels = (1 << n)-1
    if serial:
        cols = tuple(1 << x for x in range(n))
        return Program(b, cols, tuple(Group((Box(c, all_labels ^ c),)) for c in cols))
    w = next(r for r in range(2*b+1) if comb(r, r//2) >= n)
    tags = [v for v in range(1 << w) if v.bit_count() == w//2][:n]
    cols = tuple(where(n, lambda x: tags[x] & (1 << j)) for j in range(w))
    complements = tuple(all_labels ^ c for c in cols)
    listeners = tuple(Box(c, all_labels ^ c) for c in cols)
    return Program(b, cols, (Group(listeners),), complements)


def split(b, m):
    require(natural(b) and natural(m) and 0 < m <= b, "Invalid number of blocks")
    k, p = divmod(b, m)
    return (k,)*(m-p)+(k+1,)*p


def layout(b, m, style):
    """Choose numbers of coordinates. Each tuple is one early or paired slot."""
    labels(b)
    require(style in ("single", "dual", "mixed"), "Unknown style")
    if style == "dual":
        require(natural(m), "Invalid dual schedule")
        blocks = split(b, 2*m)
        return tuple(zip(blocks[::2], blocks[1::2], strict=True))
    return tuple(split(d, 2) if style == "mixed" and d >= 4 else (d,) for d in split(b, m))


def inner(b, m, style="mixed"):
    """One-hot block values. Share all nonzero columns across both contacts."""
    n = labels(b)
    offset = 0
    columns = []
    groups = []
    for shape in layout(b, m, style):
        early = []
        late = []
        paired = len(shape) == 2
        for w in shape:
            cells = [0]*(1 << w)
            for x in range(n):
                cells[(x >> offset) & ((1 << w)-1)] |= 1 << x
            columns.extend(cells[0 if paired else 1:])
            for value, test in enumerate(cells):
                odd = where(n, lambda y: ((y >> offset) & value).bit_count() % 2)
                if value:
                    early.append(Box(test, odd))
                if paired:
                    late.append(Box(test, ((1 << n)-1) ^ odd))
            offset += w
        groups.append(Group(tuple(early), tuple(late), paired))
    return Program(b, tuple(columns), tuple(groups))
