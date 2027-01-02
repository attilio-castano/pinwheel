"""Two independently prioritized grant lists on one wire.

    p = Pair(Jobs((0, 1), 3), Jobs((0, 0), 2))
    grants = p.proposals()
    test, policy = p.passive()
    assert policy[test.report().count] == "1"

A, B belong to different providers. Each job is spoken for once per
provider. The preparation vote sets each request register. Decisions,
dates and bills are never used in constructing the programs.
"""
from dataclasses import dataclass, replace

from streaming_wire_cases import require

from .admissions import Jobs
from .flow import A, B, BOTH, Program, Pulse, Slot, Vote
from .flow_date_attach import Exit
from .flow_dates import first_free
from .flow_register import load, mask
from .flow_repair import priority
from .flow_share import lanes
from .flow_tap import tap


def bidder(provider):
    n = provider.n
    return Program(n, (load(n, n, provider.requests),)) + priority(provider.rows, n)


def observe(p, change, sample=0):
    """Set grant listeners and the meter mask. Preserve the preparation."""
    slots = [p.slots[0]]
    for s in p.slots[1:]:
        a = replace(s.a, listeners=s.a.listeners | change(s.a.speakers, s.b.speakers))
        b = replace(s.b, listeners=s.b.listeners | change(s.b.speakers, s.a.speakers))
        slots.append(replace(s, a=a, b=b, sample=sample))
    return Program(p.sites, tuple(slots))


def publish(p, start, *, offset=0):
    return Exit(p, tuple((f"job{i-start}", i) for i in range(start, p.sites)), offset)


def retired(p):
    """Convert a program with one setup slot to a source of occupied dates.

    After setup each site must have exactly one potential speaking slot.
    Restrict this fast path to the retained-marker case. Any meter reads
    are replaced by the publication of the set of dates.
    """
    require(p.slots and all(isinstance(s, Pulse) and not s.expire for s in p.slots),
            "Keep both markers")
    named = 0
    slots = [replace(p.slots[0], sample=0)]

    def finish(v):
        return replace(v, listeners=v.listeners | v.speakers) if v and v.speakers else v
    for s in p.slots[1:]:
        here = (s.a.speakers if s.a else 0) | (s.b.speakers if s.b else 0)
        require(not named & here, "Repeated speaking turn")
        named |= here
        slots.append(replace(s, a=finish(s.a), b=finish(s.b), sample=0))
    require(named == p.group, "Unused site can hide the last gap")
    return publish(Program(p.sites, tuple(slots)), 0)


@dataclass(frozen=True)
class Pair:
    left: Jobs
    right: Jobs

    def __post_init__(self):
        require(isinstance(self.left, Jobs) and isinstance(self.right, Jobs)
                and self.left.n == self.right.n, "Need two providers of the same jobs")

    @property
    def n(self):
        return self.left.n

    def reference(self):
        """Independent greedy schedules, shared by the tests only."""
        return self.left.schedule()[0], self.right.schedule()[0]

    def proposals(self):
        """Keep the grant registers. The meter counts double grants."""
        return lanes(bidder(self.left), bidder(self.right))

    def missing(self, *, count=False):
        """Keep both grant registers and the bitmap of every gap."""
        require(type(count) is bool, "Bad meter choice")
        p = self.proposals()
        if not count:
            p = observe(p, lambda own, other: 0)
        return tap(p, ((0,)+(0,)*i+(BOTH,)+(0,)*(self.n-1-i) for i in range(self.n)))

    def passive(self):
        """Duplicate count plus one bit for any hole. Accept iff the sum vanishes."""
        p = self.missing(count=True)
        test = Slot(Vote(mask(self.n) << (2*self.n)), sample=A)
        return p + Program(p.sites, (test,)), "1"+"0"*(self.n+1)

    def reassign(self, rows, sample=None):
        """Filter all gaps using another provider's conflicts. No read at the seam."""
        require(len(rows) == self.n, "Different job set")
        p = self.missing()
        return p + priority(rows, p.sites, 2*self.n, sample)

    def exclusive(self):
        """Lose duplicate winners. Check two jobs per additional meter question."""
        n = self.n
        p = observe(self.proposals(), lambda own, other: other)

        def test(i):
            return Vote((1+(1 << n)) << i)
        slots = tuple(Slot(test(i), test(i+1), BOTH) if i+1 < n else Slot(test(i), sample=A)
                      for i in range(0, n, 2))
        return p + Program(p.sites, slots), "0"*len(slots)+"1"

    def remembered(self):
        """No meter. Each hit date must be different. Includes one spare."""
        n = self.n
        p = observe(self.proposals(), lambda own, other: 0)
        streams = ((0,)+tuple(A if i <= j else B if i == j+1 else 0 for j in range(n))
                   for i in range(n+1))
        return publish(tap(p, streams), 2*n, offset=1)

    def gap(self, *, keep=False):
        """Return a detector bank and the date to start looking for holes.

        Preserve all three registers with keep=True. Otherwise each provider
        retires its own winners. Skip private setup dates in the latter case.
        """
        require(type(keep) is bool, "Bad register choice")
        if keep:
            return publish(self.missing(), 2*self.n, offset=1), 0
        return retired(self.proposals()), 1


def first_gap(source):
    return first_free(*(source.date(name) for name, _ in source.bindings))
