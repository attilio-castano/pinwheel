"""Book a sequence of complete crews. See collective-crews.md.

Each person can enter at most one race per job. Highest bid wins.
Use Job.by_id() to break ties in favor of higher site numbers.
A missing role cancels the entire job. Queue the next job immediately.
"""

from dataclasses import dataclass

from streaming_wire_cases import require

from .flow import Program, Slot, Vote, natural
from .flow_register import load, mask
from .flow_screen import Block, guarded
from .opportunities import decode
from .standings import Balance


@dataclass(frozen=True)
class Bid:
    role: int
    key: int


@dataclass(frozen=True)
class Job:
    widths: tuple[int, ...]    # One bid width per role, MSB first.
    bids: tuple[Bid | None, ...]   # One locally chosen bid per person, or sit out.

    def __post_init__(self):
        require(type(self.widths) is tuple and len(self.widths) >= 2 and
                all(map(natural, self.widths)), "Need at least two role widths")
        require(type(self.bids) is tuple and self.bids and all(b is None or
                (isinstance(b, Bid) and natural(b.role) and b.role < len(self.widths) and
                 natural(b.key) and b.key.bit_length() <= self.widths[b.role]) for b in self.bids),
                "Invalid bid")

    @property
    def sites(self):
        return len(self.bids)

    @property
    def slots(self):
        return len(self.widths)+3+sum(self.widths)

    def by_id(self):
        k = (self.sites-1).bit_length()
        return Job(tuple(w+k for w in self.widths),
                   tuple(None if b is None else Bid(b.role, (b.key << k) | i)
                         for i, b in enumerate(self.bids)))

    def program(self):
        group = mask(self.sites)
        roles = [0]*len(self.widths)
        for i, bid in enumerate(self.bids):
            if bid is not None:
                roles[bid.role] |= 1 << i
        cols = []
        for k, width in enumerate(self.widths):
            for bit in reversed(range(width)):
                high = sum(1 << i for i, b in enumerate(self.bids) if b is not None
                           and b.role == k and b.key >> bit & 1)
                cols.append(Slot(a=Vote(group ^ high), b=Vote(high, roles[k] ^ high)))
        gate = Block(tuple(roles), pivot=True, ticket=True)
        return guarded(Program(self.sites, tuple(cols)), (gate,), sum(roles), sample=True)


def booking(sites, enabled, jobs):
    """The policy indexes the number of complete jobs, from zero to len(jobs)."""
    require(natural(sites) and sites, "Invalid number of participants")
    slots = [load(sites, sites, enabled)]
    for job in jobs:
        require(isinstance(job, Job) and job.sites == sites, "Job roster changed size")
        slots.extend(job.program().slots)
    return Program(sites, tuple(slots))


def tickets(tape, dates):
    """One endpoint can decode its own assignment without any other dates."""
    return tuple(decode(Balance.read(tape, pair)) for pair in dates)
