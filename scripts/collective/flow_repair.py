"""Decentralized retry selection after cumulative confirmations.

Bit k of marks confirms j < k. Reporter i may veto any j <= i.
In the second stage job i privately lists the earlier repairs that
conflict with its own. It receives at most one grant, in priority order.

    q = Queue(1 << 3, (0, 0, 1, 2), (0, 1, 2, 4))
    p = q.program()
    grants = p.report().finish.ready(p.group) & 15
    assert grants == q.reference()[1]

reference() is an oracle, never a part of compilation.
"""
from dataclasses import dataclass
from functools import reduce
from operator import or_

from streaming_wire_cases import require

from .admissions import Jobs
from .flow import A, B, Program, Slot, Vote, natural
from .flow_register import mask
from .flow_place import pack
from .flow_tap import listener, record


def sources(rows, j):
    """Transpose independently owned masks into a column, one bit per owner."""
    return sum((row >> j & 1) << i for i, row in enumerate(rows))


def priority(rows, sites, offset=0, sample=None):
    """Filter a register of requests. A winner blocks later neighbors only.

    Site offset+i is ready iff i requests service. With sample=None, count
    all grants. With sample=j, report just j. All other sites are preserved.
    """
    n = len(rows)
    Jobs(rows, 0)
    require(natural(sites) and natural(offset) and offset+n <= sites and
            (sample is None or natural(sample) and sample < n), "Bad grant layout or sample")
    return Program(sites, tuple(
        Slot(a=Vote(1 << (offset+j), sources(rows, j) << offset),
             sample=A if sample is None or sample == j else 0)
        for j in range(n)))


@dataclass(frozen=True)
class Queue:
    marks: int
    vetoes: tuple
    rows: tuple

    def __post_init__(self):
        Jobs(self.rows, 0)
        require(natural(self.marks) and self.marks.bit_length() <= self.n+1 and
                type(self.vetoes) is tuple and len(self.vetoes) == self.n and
                all(natural(v) and v.bit_length() <= i+1 for i, v in enumerate(self.vetoes)),
                "A veto must come from the item or a later reporter")

    @property
    def n(self):
        return len(self.rows)

    @property
    def u(self):
        return mask(self.n)

    def reference(self):
        """Software with access to all offers, votes and edges."""
        last = max(0, self.marks.bit_length()-1)
        retries = (self.u ^ mask(last)) | reduce(or_, self.vetoes)
        granted, _ = Jobs(self.rows, retries).schedule()
        return retries, granted

    def send(self):
        """Only offers. Sites 0..n-1 are the reporters, n the source of A."""
        n = self.n
        return Program(n+1, tuple(
            Slot(a=Vote((self.marks >> j & 1) << n),
                 b=Vote(sources(self.vetoes, j)) if j < n else None,
                 expire=0 if j < n else B) for j in range(n+1)))

    def listen(self, *, separate=False):
        """Every B_j is still a live offer. At j no reporter i >= j
        has listened yet. Capture B_j on its owner's site after voting.
        """
        require(type(separate) is bool, "Bad layout")
        p = self.send()
        if separate:
            return record(p, ((B, j) for j in range(self.n)))
        possible = (p.group ^ mask(j) for j in range(self.n+1))
        streams = (listener(self.n+1, B, j) for j in range(self.n))
        result, layout = pack(p, possible, streams)
        require(layout.assignment == tuple(range(self.n)), "Unexpected retry layout")
        return result

    def program(self, *, separate=False, sample=None):
        """Record and then grant without reading the register at the seam."""
        p = self.listen(separate=separate)
        return p + priority(self.rows, p.sites, self.n+1 if separate else 0, sample)

    def check(self, *, separate=False, sample=None, raw=None):
        p = self.program(separate=separate, sample=sample)
        prior = self.listen(separate=separate)
        q = prior.report()
        offset = self.n+1 if separate else 0
        retries, granted = self.reference()
        require(q.votes == self.send().report().votes, "Veto suppressed")
        require(q.finish.ready(p.group) == p.group ^ ((self.u ^ retries) << offset)
                and q.finish.late == 0, "Invalid retry register")
        z = p.report()
        grants = z.votes[self.n+1:]
        require(grants == tuple(granted >> j & 1 for j in range(self.n)), "Wrong grants")
        require(z.finish.ready(p.group) == p.group ^ ((self.u ^ granted) << offset)
                and z.finish.late == 0, "Invalid grant register")
        require(z.count == (granted.bit_count() if sample is None else granted >> sample & 1),
                "Invalid selected count")
        if raw is not None:
            policy = "".join(str(i % 2) for i in range(p.questions+1))
            tape = p.split(policy)
            p.check(tape, raw(tape), policy)
        return z
