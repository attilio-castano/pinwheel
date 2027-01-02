"""Write local scripts and compose timed interactions.

Use Script(Hold(...), Wait(...), Every(...)) for one device. Date and
first_free compose reply times across devices. For conditional holds
on one shared line use the slot language below. See FlowProgram.lean.

Masks are little-endian sets of sites. A and B are two times in one slot.
At either time a nonempty set of free speakers can put listeners on hold.
An expiring hold lapses only on a negative vote. Release(side) guarantees
a quiet window after the last vote. Only free sites speak or take new holds.
Both votes see the same initial set. A wins on a double hit.

Write a generator of Slot, Release and Ballot instructions. schedule() is
static. report() predicts effects without running the physical transducers.
Use Program(sites, tuple(pulses)) for an explicitly timed block.
The extra phase is local to it. Blocks and ordinary schedules compose with +.
"""

from dataclasses import dataclass, field, replace

from .checks import natural, require
from .contacts import Every, Hold, Script, Wait, place, pulse, sinks
from .dates import Date, Specification, Timing, first_free, nets, probe
from .fabric import Site, fabric

A, B = 1, 2
BOTH = A | B


@dataclass(frozen=True)
class Vote:
    speakers: int
    listeners: int = 0

    def __post_init__(self):
        require(natural(self.speakers) and natural(self.listeners), "Invalid site mask")


@dataclass(frozen=True)
class Quiet(Vote):
    """Static silence. Preserve listener bits even when nobody can speak."""
    speakers: int = field(init=False, default=0)


def quiet(v):
    # Vote(0) may be a private input and cannot authorize an optimization.
    return v is None or isinstance(v, Quiet)


@dataclass(frozen=True)
class Pulse:
    """A fully timed interaction inside a checked block. Use Slot for ordinary votes."""
    a: Vote | None = None
    b: Vote | None = None
    sample: int = 0
    expire: int = 0  # omit these renewal markers. A positive vote still renews.

    def __post_init__(self):
        require(all(v is None or isinstance(v, Vote) for v in (self.a, self.b)) and
                all(natural(x) and x <= BOTH for x in (self.sample, self.expire)), "Bad slot")
        require(not (self.a and self.b and self.a.speakers & self.b.speakers),
                "A site cannot offer twice")

    @property
    def ordered(self):
        return not self.expire & A or quiet(self.b)

    def lower(self):
        from . import duplex
        a, b = self.a or Vote(0), self.b or Vote(0)
        return duplex.Action(a.speakers, b.speakers, a.listeners, b.listeners, BOTH ^ self.expire)


@dataclass(frozen=True)
class Slot(Pulse):
    """One order-preserving step. The three states suffice at either end."""

    def __post_init__(self):
        super().__post_init__()
        require(self.ordered, "Late vote during early expiry")

    def permits(self, release):
        # An early release must also avoid a late pulse (Flow.hidden).
        return quiet(self.b) and (quiet(self.a) or release == B)


@dataclass(frozen=True)
class Release:
    side: int

    def __post_init__(self):
        require(natural(self.side) and 0 < self.side <= BOTH, "Missing release side")


@dataclass(frozen=True)
class Ballot:
    """Every free site answers yes or no. The controller owns the enable."""
    yes: Vote
    enable: bool = True
    sample: bool = True

    def __post_init__(self):
        require(isinstance(self.yes, Vote) and type(self.enable) is type(self.sample) is bool,
                "Invalid ballot")

    def expand(self, group):
        a = self.yes.speakers if self.enable else 0
        return Slot(Vote(a, self.yes.listeners), Vote(group ^ a), A if self.sample else 0)


@dataclass(frozen=True)
class Holds:
    early: int = 0
    late: int = 0

    def __post_init__(self):
        require(natural(self.early) and natural(self.late) and not self.early & self.late,
                "Overlapping or invalid holds")

    def ready(self, group):
        return group & ~(self.early | self.late)

    def step(self, group, slot):
        """One simultaneous step. Return the vote, speakers and resulting holds."""
        require(slot.ordered, "Need the phase inside a block")
        word, speakers, result, _ = self._tick(group, slot, 0)
        return word, speakers, result

    def _tick(self, group, slot, at_five):
        """Flow.after allows merging phases 6 and 7. Keep one mask for phase 5."""
        ready = self.ready(group)
        a = ready & slot.a.speakers if slot.a else 0
        b = ready & slot.b.speakers if slot.b else 0
        early = 0 if slot.expire & A and not a else self.early
        late = 0 if slot.expire & B and not b else self.late
        if a:
            early |= ready & slot.a.listeners
        if b:
            late |= ready & slot.b.listeners & ~early
            if not a and slot.expire & A:
                # At 5 the old self-pulse still meets B. At 4 a B listener is required.
                late |= at_five | (self.early & slot.b.listeners)
        if not a:
            at_five = early
        return bool(a)+2*bool(b), a | b, Holds(early, late), at_five


@dataclass(frozen=True)
class Report:
    start: Holds
    finish: Holds
    votes: tuple[int, ...]
    offers: tuple[int, ...]
    holds: tuple[int, ...]
    count: int  # successful sampled votes, excluding unmeasured slots

    def followed_by(self, tail):
        """Join two stages without installing, draining or reinitializing."""
        require(self.finish == tail.start and len(self.offers) == len(tail.offers),
                "Incompatible boundary")

        def add(a, b):
            return tuple(i+j for i, j in zip(a, b, strict=True))
        return Report(self.start, tail.finish, self.votes+tail.votes, add(self.offers, tail.offers),
                      add(self.holds, tail.holds), self.count+tail.count)


@dataclass(frozen=True)
class Program:
    sites: int
    slots: tuple[Pulse | Ballot, ...]

    def __post_init__(self):
        require(natural(self.sites) and self.sites and type(self.slots) is tuple, "Bad program")
        aligned = False
        for op in self.slots:
            require(isinstance(op, (Pulse, Ballot)), "Unscheduled operation")
            if isinstance(op, Pulse):
                # Flow.certified. Silence at A must be a declaration, independent of data.
                require(aligned or op.ordered, "Declare a quiet A before crossing phases")
                aligned |= quiet(op.a)
            for v in (op.yes,) if isinstance(op, Ballot) else (op.a, op.b):
                require(v is None or (v.speakers | v.listeners).bit_length() <= self.sites,
                        "Unknown participant")

    @property
    def group(self):
        return (1 << self.sites)-1

    @property
    def questions(self):
        return sum(bool(op.sample) for op in self.slots)

    def __add__(self, other):
        require(isinstance(other, Program) and other.sites == self.sites, "Different groups")
        return Program(self.sites, self.slots+other.slots)

    def expanded(self):
        for op in self.slots:
            yield op.expand(self.group) if isinstance(op, Ballot) else op

    def events(self, start=Holds()):
        """No initial offers, automatic trailing blank or installation included."""
        group = self.group
        require(isinstance(start, Holds) and (start.early | start.late) <= group, "Unknown initial site")
        # Starting all early holds at 4 is one representative of the input pool.
        at_five = 0
        for op in self.expanded():
            word, speakers, start, at_five = start._tick(group, op, at_five)
            yield word, speakers, start

    def report(self, start=Holds()):
        result = start
        words = []
        offers = [0]*self.sites
        holds = [0]*self.sites
        count = 0
        for op, (word, speakers, result) in zip(self.slots, self.events(start), strict=True):
            words.append(word)
            mask = int(op.sample)
            count += bool(mask) and (word & mask) == mask
            busy = result.early | result.late
            for i in range(self.sites):
                offers[i] += speakers >> i & 1
                holds[i] += busy >> i & 1
        return Report(start, result, tuple(words), tuple(offers), tuple(holds), count)

    def split(self, policy, *, local_enables=False):
        """Two scheduled votes. The meter charges one for each unmeasured slot."""
        require(type(policy) is str and len(policy) == self.questions+1 and set(policy) <= set("01"),
                "One policy bit per possible count")
        require(local_enables is True or all(not isinstance(s, Ballot) for s in self.slots),
                "The split layout needs locally known ballot enables")
        from . import duplex
        return duplex.Tape(self.sites, tuple(s.lower() for s in self.expanded()),
                           tuple(int(s.sample) for s in self.slots),
                           "0"*(len(self.slots)-self.questions)+policy)

    def check(self, tape, trace, policy, marker_lag=0):
        """Compare both clocks, all votes and the independent RX bit, starting free."""
        require(tape.teams == self.sites and tape.active == len(self.slots), "Wrong dimensions")
        count = trace.check(tape, marker_lag)
        x = self.report()
        expected = len(self.slots)-self.questions+x.count
        require(len(policy) == self.questions+1 and count == expected and
                trace.answer == int(policy[x.count]), "Count or policy differs")
        observed = tuple(trace.bus[j+4] + 2*trace.bus[j+6] for j in range(0, tape.period, 12))
        require(observed == x.votes+(0,), "Public answers differ")
        last = 12*(tape.active-1)
        for i, (r, d) in enumerate(zip(x.offers, x.holds, strict=True)):
            end = A if x.finish.early >> i & 1 else B if x.finish.late >> i & 1 else 0
            phase = next((t-last for t in trace.mute[i] if last <= t < last+12), 0)
            require({0: 0, 4: A, 5: A, 6: B, 7: B}.get(phase) == end, "Wrong final hold")
            require(trace.dates[i] == (tape.period + 4*(tape.active-r)+4,
                                       tape.clear + 12*(tape.active-d)+4), "Private dates differ")
        return x

    def check_overlap(self, tape, trace):
        """Verify shared answers, parity, private holds and both completion dates."""
        require(tape == self.overlap(), "Unexpected overlap lowering")
        x = self.report()
        votes = tuple(trace.broadcast[k+4] for k in range(0, tape.period, 12))
        require(votes == tuple(v & A for v in x.votes)+(0,), "Public answers differ")
        require(trace.sample == tape.period+7+4*(self.questions-x.count) and
                trace.exported == x.count % 2, "Wrong overlap sample")
        for i, (r, d) in enumerate(zip(x.offers, x.holds, strict=True)):
            # A hit at 4 or 5 in the last data slot drives the detector at 9.
            require(trace.detector[i][12*(tape.active-1)+9] == (x.finish.early >> i & 1),
                    "Wrong final inhibition")
            require(trace.dates[i] == (tape.period + 4*(tape.active-r)+4,
                                       tape.clear + 12*(tape.active-d)+4), "Private dates differ")
        return x

    def overlap(self):
        """One answer, separate veto port, parity of sampled answers and a single clock."""
        require(self.slots and self.questions and all(isinstance(s, Ballot) for s in self.slots),
                "Need ballots with at least one sampled answer")
        anchor = self.group
        for s in self.slots:
            anchor &= ~s.yes.listeners
        require(anchor, "Renewal needs a participant never put on hold")
        from . import inhibition
        ops = tuple(inhibition.Mask(s.yes.speakers, s.yes.listeners, s.enable) for s in self.slots)
        return inhibition.Tape(self.sites, ops, tuple(j for j, s in enumerate(self.slots) if s.sample))


def schedule(sites, instructions, *, fuse=True):
    """Pack releases into empty windows based on declarations alone.

    This preserves the pool and sampled answers. Charges and absolute dates
    belong to the scheduled program, so compute receipts after packing.
    """
    require(type(fuse) is bool, "Invalid packing mode")
    slots = []
    for op in instructions:
        if isinstance(op, Release):
            if fuse and slots and isinstance(slots[-1], Slot):
                last = slots[-1]
                if last.permits(op.side):
                    slots[-1] = replace(last, expire=op.side | last.expire)
                    continue
            op = Slot(expire=op.side)
        require(isinstance(op, (Slot, Ballot)), "Use Program directly for timed blocks")
        slots.append(op)
    return Program(sites, tuple(slots))


def from_sites(local, *, sample=0, early_only=False):
    """Transpose one column of (offer, listen) per site. Declare quiet B at build time."""
    left = right = early = late = 0
    for i, (offer, listen) in enumerate(local):
        require(natural(offer) and offer <= B and natural(listen) and listen <= BOTH,
                "Invalid local declaration")
        bit = 1 << i
        if offer == A:
            left |= bit
        if offer == B:
            right |= bit
        if listen & A:
            early |= bit
        if listen & B:
            late |= bit
    require(not early_only or not (right | late), "Late contact in A-only slot")
    return Slot(Vote(left, early), None if early_only else Vote(right, late), sample)


@dataclass(frozen=True)
class Round:
    """A run of comparisons, an A decision and a release of B."""
    width: int
    last: int = 0      # sample the last comparison
    decision: int = 0  # sample the decision

    def __post_init__(self):
        require(natural(self.width) and (self.width or not self.last) and
                all(natural(x) and x <= BOTH for x in (self.last, self.decision)),
                "Invalid round length or sample")


def rounds(streams, rows, *, initial=0):
    """One setup column then one local column per comparison and decision."""
    streams = tuple(streams)
    grid = zip(*streams, strict=True)

    def column(*, sample=0, early_only=False):
        local = next(grid, None)
        require(local is not None, "Missing local column")
        return from_sites(local, sample=sample, early_only=early_only)

    def instructions():
        yield column(sample=initial, early_only=True)
        for row in rows:
            for j in range(row.width):
                yield column(sample=row.last if j+1 == row.width else 0)
            yield column(sample=row.decision, early_only=True)
            yield Release(B)
        require(next(grid, None) is None, "Extra local column")

    return schedule(len(streams), instructions())
