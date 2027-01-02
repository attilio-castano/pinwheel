"""Share sites between sources and passive observations, starting ready.

last[i] is the last possible offer, -1 for an idle site or None when
reserved. first[j] is a listener's first contact or the end of the
program. Each site may take one stream. Offers see the incoming state.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .flow import BOTH, Ballot, Program, natural
from .flow_tap import _place


@dataclass(frozen=True)
class Placement:
    last: tuple
    first: tuple
    assignment: tuple
    extra: int
    cut: int

    def deficit(self, at):
        return (sum(f <= at for f in self.first) -
                sum(t is not None and t <= at for t in self.last))


def plan(last, first):
    """Minimize new sites with a cut witnessing the optimum when positive."""
    last, first = tuple(last), tuple(first)
    require(all(t is None or type(t) is int and t >= -1 for t in last)
            and all(natural(t) for t in first), "Bad deadline")
    ready = sorted((t, i) for i, t in enumerate(last) if t is not None)
    order = sorted((t, j) for j, t in enumerate(first))
    assignment = [None]*len(order)
    used = extra = cut = 0
    for deadline, j in order:
        if used < len(ready) and ready[used][0] <= deadline:
            assignment[j] = ready[used][1]
            used += 1
        else:
            # All earlier eligible sites are used. Every new site
            # assigned so far was forced by this prefix of the order.
            assignment[j] = len(last)+extra
            extra += 1
            cut = deadline
    layout = Placement(last, first, tuple(assignment), extra, cut)
    require(max(0, layout.deficit(cut)) == extra, "Invalid placement certificate")
    return layout


def pack(p, possible, listeners):
    """Return (program, placement). Use public offer envelopes, even for a private zero.

    Start ready. Any existing listener is reserved. Expand ballots first.
    Each compatible site speaks for the last time before or when it first
    listens. Its new state belongs to that observation until the next block.
    """
    require(isinstance(p, Program) and all(not isinstance(s, Ballot) for s in p.slots),
            "Provide a split source")
    possible = tuple(possible)
    streams = tuple(tuple(s) for s in listeners)
    n = len(p.slots)
    require(len(possible) == n and all(natural(m) and not m & ~p.group for m in possible),
            "Need one offer mask per slot")
    require(all(len(s) == n and all(natural(b) and b <= BOTH for b in s)
                for s in streams), "Provide all listening times")
    reserved = 0
    last = [-1]*p.sites
    for j, (op, mask) in enumerate(zip(p.slots, possible, strict=True)):
        for v in (op.a, op.b):
            if v:
                require(not v.speakers & ~mask, "Offer outside declared envelope")
                reserved |= v.listeners
        while mask:
            i = mask.bit_length()-1
            last[i] = j
            mask ^= 1 << i
    for i in range(p.sites):
        if reserved >> i & 1:
            last[i] = None
    first = (next((j for j, m in enumerate(s) if m), n) for s in streams)
    layout = plan(last, first)
    return _place(p, streams, layout.assignment, p.sites+layout.extra), layout
