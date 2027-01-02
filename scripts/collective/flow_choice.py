"""Compile a tree of tied blocks, simultaneous awards and exclusive preferences.

    lane = block(1).prefer(block(1))
    plan = lane.both(lane)
    pair = plan.prefer(plan)    # the first nonempty bank gets both lanes

The left child gets the low job indices. No intermediate host branches.
See FlowChoiceCode.lean. select() uses the inputs as an independent oracle.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property
from itertools import zip_longest

from streaming_wire_cases import require

from .flow import Program, Slot, Vote, natural
from .flow_register import mask


@dataclass(frozen=True)
class Rule:
    n: int
    children: tuple[Rule, Rule] | tuple[()] = ()
    exclusive: bool = False

    def __post_init__(self):
        require(natural(self.n) and self.n and type(self.exclusive) is bool and
                type(self.children) is tuple and (
                    (not self.children and not self.exclusive) or
                    len(self.children) == 2 and all(isinstance(q, Rule) for q in self.children)
                    and self.n == sum(q.n for q in self.children)), "Invalid priority tree")

    def prefer(self, other):
        return Rule(self.n+other.n, (self, other), True)

    def both(self, other):
        return Rule(self.n+other.n, (self, other))

    def select(self, x):
        require(natural(x) and x.bit_length() <= self.n, "Unknown requester")
        if not self.children:
            return x
        a, b = self.children
        left = a.select(x & mask(a.n))
        if left and self.exclusive:
            return left
        return left | (b.select(x >> a.n) << a.n)

    @cached_property
    def teams(self):
        if not self.children:
            return 1
        a, b = (q.teams for q in self.children)
        return a+b if self.exclusive else a*b

    def _compile(self, simultaneous):
        if not self.children:
            return ()
        left, right = self.children
        a, b = (q.batch if simultaneous else q.votes for q in self.children)

        def merge(u, v):
            return Vote(u.speakers | v.speakers << left.n, u.listeners | v.listeners << left.n)

        here = (Vote(mask(left.n), mask(right.n) << left.n),) if self.exclusive else ()
        if self.exclusive and not simultaneous:
            # At most one subtree has any live jobs after 'here'.
            return here + tuple(merge(u, v) for u, v in zip_longest(a, b, fillvalue=Vote(0)))
        return here + a + tuple(merge(Vote(0), v) for v in b)

    @cached_property
    def batch(self):
        """Flat OR questions. Every question sees the original demand."""
        return self._compile(True)

    @cached_property
    def votes(self):
        """Sequential OR questions. Each question sees only survivors."""
        return self._compile(False)

    def program(self):
        return Program(self.n, tuple(Slot(a=v) for v in self.votes))


def block(n):
    """Keep all requesters in this block together."""
    return Rule(n)


def repeat(q, count, combine):
    """Balance the two subtrees, including nonpowers of two."""
    require(natural(count) and count, "Empty policy")
    if count == 1:
        return q
    k = count // 2
    return combine(repeat(q, k, combine), repeat(q, count-k, combine))


def banks(count, lanes, width):
    """Choose the first nonempty bank, then the first requester in each lane."""
    lane = repeat(block(1), width, Rule.prefer)
    return repeat(repeat(lane, lanes, Rule.both), count, Rule.prefer)
