"""Compose transformations of the ready roster. See FlowHubRate and FlowListenRole.

    bank = Rows(3)
    p = bank.load(5) + bank.table([7-i for i in range(8)]) + bank.observe(2)
    assert p.report().count == 1

Only load depends on the private input. Each site chooses its own bit there.
The function and observing group are public to the offline compiler. An
observation contributes one question to the common meter and restores all
the data. Use + to attach another block without a reset or host decision.
"""

from collections import OrderedDict
from dataclasses import dataclass
from enum import Enum, auto

from streaming_wire_cases import require

from .flow import A, B, Program, Quiet, Slot, Vote, natural
from .flow_four import group
from .flow_inplace import Edit, edits
from .flow_register import rows, validate


class Alphabet(Enum):
    TRIO = auto()    # A, B, protect. Only one time can have a vote.
    DUO = auto()     # A, ballot. One offer and one listener per site.
    DOUBLE = auto()  # Alternative ballot with a double listener.


TRIO, DUO, DOUBLE = Alphabet


def walk(n, values):
    """O(2**n) dictionary operations. Emit the steps of Hub.plan around 0.

    At label i, f[i] is the destination wanted by all current occupants.
    With no missing target this is a permutation. Otherwise rename an
    unwanted destination to zero and use zero to mark vacant labels.
    """
    group(n)
    validate(n, values)
    left = OrderedDict.fromkeys(rows(n))
    wanted = set(values)
    hole = next((i for i in left if i not in wanted), None)
    del left[0]
    f = list(values)
    if hole is not None:
        f = [v or hole for v in f]
    while f[0] or left:
        b = f[0]
        if not b:
            b = next(iter(left))
            if f[b] == b or hole is not None and not f[b]:
                del left[b]
                continue
            if hole is not None:
                del left[b]
        elif b in left:
            del left[b]
        else:
            require(hole is not None and f[b] in (0, b), "Cannot overwrite an unfinished label")
            yield Edit(0, b, True)
            f[0], f[b] = 0, b
            continue
        yield Edit(0, b)
        f[0], f[b] = f[b], f[0]
    if hole is not None:
        yield Edit(0, hole)


@dataclass(frozen=True)
class Rows:
    n: int
    alphabet: Alphabet = DUO

    def __post_init__(self):
        group(self.n)
        require(isinstance(self.alphabet, Alphabet), "Unknown alphabet")

    @property
    def u(self):
        return group(self.n)

    @property
    def rate(self):
        return 29 if self.alphabet is TRIO else 18

    def _check(self, x):
        require(natural(x) and x <= self.u, "Mask outside the roster")

    def early(self, m):
        """A(m). Expire A holds on silence."""
        self._check(m)
        other = None if self.alphabet is TRIO else Quiet(self.u ^ m)
        return Slot(Vote(self.u, m), other, expire=A)

    def late(self, m):
        self._check(m)
        require(self.alphabet is TRIO, "Only Trio has B(m)")
        return Slot(b=Vote(self.u, m), expire=B)

    def protect(self, m, *, sample=False):
        self._check(m)
        require(self.alphabet is TRIO and type(sample) is bool, "Expected Trio protection")
        return Slot(b=Vote(m, self.u ^ m), sample=B if sample else 0)

    def ballot(self, cross=0, same=0, *, sample=False):
        """Late-to-early and late-to-late sites. Remaining sites are early-to-late.

        DOUBLE also listens early on the late-to-late sites.
        """
        self._check(cross)
        self._check(same)
        require(self.alphabet is not TRIO and type(sample) is bool and not cross & same,
                "Expected disjoint ballot roles")
        b = cross | same
        early = b if self.alphabet is DOUBLE else cross
        return Slot(Vote(self.u ^ b, early), Vote(b, self.u ^ cross), expire=B,
                    sample=B if sample else 0)

    def load(self, x):
        self._check(x)
        return Program(self.n, (self.early(self.u ^ x),))

    def observe(self, d):
        """Submit one late vote of d to the meter, then restore the roster."""
        self._check(d)
        if self.alphabet is TRIO:
            w = self.protect(d, sample=True), self.late(self.u), self.late(0)
        elif self.alphabet is DUO:
            w = self.ballot(same=d, sample=True), self.ballot()
        else:
            w = self.ballot(d, self.u ^ d), self.ballot(d, sample=True), self.ballot()
        return Program(self.n, w)

    def _trio(self, d, full, merge):
        a, b, protect = self.early, self.late, self.protect
        e = self.u ^ d
        prefix = (protect(d), a(0), protect(e), b(e), b(d), protect(d), b(d), b(self.u))
        if merge:
            return prefix + (protect(e), a(0), a(self.u), b(0))
        if full:
            return prefix + (a(self.u), b(0), a(self.u), b(0))
        return prefix + (a(d), a(e), b(0), protect(e), b(e), a(0), protect(e), a(self.u), b(0))

    def _duo(self, d, full, merge):
        a, vote = self.early, self.ballot
        e = self.u ^ d
        prefix = vote(d, e), vote(d), a(0)
        if merge:
            return prefix + (vote(e), vote())
        block = vote(same=self.u)
        if full:
            return prefix + (vote(e), block, a(d), vote(self.u), a(self.u), vote())
        return prefix + (vote(d), block, a(0), a(e), vote(d), vote(d), a(d), vote(e), vote())

    def _center(self, y, merge=False):
        if not y:
            return ()
        full = y == self.u
        if full and merge:
            return (self.early(0),)
        if full and self.n == 1:
            return (self.early(self.u),)
        emit = self._trio if self.alphabet is TRIO else self._duo
        return emit(1 if full else y, full, merge)

    def edit(self, op):
        """A sparse edit. Transport both endpoints into the same coordinates."""
        require(isinstance(op, Edit), "Expected an edit")
        self._check(op.a)
        self._check(op.b)
        before = self._center(op.a)
        center = self._center(Edit(0, op.a).apply(op.b), op.merge)
        return Program(self.n, before + center + before)

    def table(self, values, *, share=True):
        """Use the empty roster across rows, or compile each edit separately."""
        require(type(share) is bool, "Invalid sharing choice")
        if share:
            words = (self._center(e.b, e.merge) for e in walk(self.n, values))
        else:
            words = (self.edit(e).slots for e in edits(self.n, values))
        return Program(self.n, tuple(s for word in words for s in word))
