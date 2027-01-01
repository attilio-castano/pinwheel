"""A reusable condition on the available participants, with no extra sites.

Each clause names a set. Pass iff each set contains an available person.
On failure block just the first clause of the next block, or everyone
before a body of ordinary votes. A owns previous retirements. A final
early vote commits the selected listeners and returns everyone else.
See the Screen.* lemmas in FlowConjoin, FlowPivot and FlowGuard.
"""

from dataclasses import dataclass

from streaming_wire_cases import require

from .flow import A, B, Program, Release, Slot, Vote, natural, schedule
from .flow_register import mask


def check(group, voters, listeners=0, silent=0):
    """All ready voters pay B. Other ready people pay A unless marked silent."""
    return Slot(a=Vote(group & ~(voters | silent)), b=Vote(voters, listeners), expire=B)


@dataclass(frozen=True)
class Block:
    clauses: tuple[int, ...]
    pivot: bool = False
    ticket: bool = False

    def __post_init__(self):
        require(type(self.clauses) is tuple and self.clauses and all(map(natural, self.clauses)),
                "Expected one or more clauses")
        require(type(self.pivot) is bool and type(self.ticket) is bool, "Invalid block mode")
        if self.pivot:
            require(len(self.clauses) >= 2 and
                    not any(m & self.clauses[-1] for m in self.clauses[1:-1]),
                    "The pivot must be separate from every middle clause")
        if self.ticket:
            require(self.pivot and not self.clauses[0] & self.clauses[-1],
                    "A ticket requires a pivot separate from the first clause")

    def slots(self, group, target):
        if self.pivot:
            first, *middle, last = self.clauses
            yield check(group, first, last, group if self.ticket else 0)
            for sources in middle:
                yield check(group, sources)
            yield check(group, last, last, first if self.ticket else 0)
            yield check(group, last, group)
            yield check(group, group, target)
        else:
            for sources, following in zip(self.clauses, self.clauses[1:]+(target,), strict=True):
                yield check(group, sources, group)
                yield check(group, group, following)


def require_all(sites, blocks, target=None):
    """Route failures through any mixture of ordinary and pivot blocks."""
    require(natural(sites) and sites, "Invalid site count")
    group = mask(sites)
    if target is None:
        target = group
    blocks = tuple(blocks)
    require(natural(target) and target <= group and all(isinstance(b, Block) for b in blocks),
            "Invalid destination or block")
    # The silence count in a marked block assumes an enabled first question.
    require(not any(b.ticket for b in blocks[1:]), "Only the first block may issue tickets")
    slots = []
    for j, b in enumerate(blocks):
        dest = blocks[j+1].clauses[0] if j+1 < len(blocks) else target
        slots.extend(b.slots(group, dest))
    return Program(sites, tuple(slots))


def guarded(body, blocks, award, *, sample=False):
    """Run the body if enabled and close up. Every slot still consumes time.

    Sample the final A vote for presence *after* the body, which need not
    equal the condition. For example, a body can silence every participant.
    """
    require(isinstance(body, Program) and type(sample) is bool and
            all(isinstance(s, Slot) and not s.expire for s in body.slots),
            "Guarded body must renew both holds")
    end = schedule(body.sites, (Slot(a=Vote(body.group, award), sample=A if sample else 0),
                                Release(B)))
    return require_all(body.sites, blocks)+body+end
