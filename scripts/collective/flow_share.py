"""Place independent programs on one wire. See FlowParallel, FlowSharedWord and FlowKey.

    plan = place((request0, request1), (other0, other1))
    program = plan.select(0, 1)

Each family enumerates its own possible programs from cold. The placement
covers their Cartesian product. No intermediate decoding or runtime search.
All read bits are protected. Concurrent samples become ONE question, the
conjunction of the selected bits. Sites and charges remain separate.
"""
from dataclasses import dataclass
from functools import cache

from streaming_wire_cases import require

from .flow import A, B, BOTH, Ballot, Holds, Program, Pulse, Quiet, Vote, natural, quiet

# Sets of admissible wire levels during local silence. See FlowAlphabet.
ABSENT, RENEW, ANSWER = 1, 2, 4
NO_VOTE, HELD, ANY = ABSENT | RENEW, RENEW | ANSWER, ABSENT | RENEW | ANSWER
WINDOWS = (ABSENT, NO_VOTE, ANY, RENEW, HELD)


@dataclass(frozen=True)
class Port:
    may: bool
    silent: bool
    allow: int

    def __post_init__(self):
        require(type(self.may) is type(self.silent) is bool and type(self.allow) is int and
                self.allow in WINDOWS and (self.silent or self.may and self.allow == ANY),
                "Invalid voting contract")

    def settings(self, peer):
        """Mask of possible settings of the shared marker, ABSENT and/or RENEW."""
        if self.may and not peer.allow & ANSWER or peer.may and not self.allow & ANSWER:
            return 0
        if self.silent and peer.silent:
            return self.allow & peer.allow & NO_VOTE
        return NO_VOTE

    def label(self):
        """Minimal three-bit label if the compiler can choose markers."""
        if not self.may:
            return WINDOWS.index(self.allow)
        return 5 if self.allow == ABSENT else 7 if self.allow & ANSWER else 6


# One representative of each class. Labels 5..7 never need the silence flag.
LABELS = tuple(Port(False, True, x) for x in WINDOWS) + tuple(
    Port(True, True, x) for x in (ABSENT, NO_VOTE, ANY))


@cache
def combine(left, right):
    """Partial commutative product on labels. None means impossible."""
    p, q = LABELS[left], LABELS[right]
    if not p.settings(q):
        return None
    return Port(p.may or q.may, True, p.allow & q.allow).label()


def _trace(p, fine):
    """Intersect local restrictions using bit sets. Both votes see the initial free set."""
    pool = Holds()
    five = seven = 0
    for op in p.expanded():
        action = op.lower()
        free = pool.ready(p.group)
        word, _, after, next_five = pool._tick(p.group, op, five)
        a, b = bool(word & A), bool(word & B)
        left = right = ANY
        if not a:
            if op.sample & A or free & action.d:
                left &= NO_VOTE
            if pool.early:
                if not action.keep & A:
                    left &= ABSENT
                else:
                    left &= RENEW if pool.early & ~five else HELD
        if not b:
            listening = free & ~(action.d if a else 0) & action.e
            if not a and not action.keep & A:
                # A hold at 5 still hears B even on a deaf site.
                listening |= five | (pool.early & action.e)
            if op.sample & B or listening:
                right &= NO_VOTE
            if pool.late:
                if not action.keep & B:
                    right &= ABSENT
                else:
                    right &= RENEW if fine and pool.late & ~seven else HELD
            seven = pool.late if action.keep & B else 0
        yield (a, left), (b, right)
        pool, five = after, next_five


def _summarize(family, fine, local_enables):
    require(family and all(isinstance(p, Program) for p in family), "Empty or invalid input family")
    n, first = family[0].sites, tuple(family[0].expanded())
    # Possibility, silence, restrictions. Intersect across inputs, never across programs.
    ports = [[False, False, ANY] for _ in range(2*len(first))]
    declared = [BOTH]*len(first)
    for p in family:
        require(p.sites == n and len(p.slots) == len(first), "Varying program shape")
        require(local_enables or all(not isinstance(op, Ballot) for op in p.slots),
                "Ballot enables must be locally known")
        for t, (s, row) in enumerate(zip(p.expanded(), _trace(p, fine), strict=True)):
            require((s.expire, s.sample) == (first[t].expire, first[t].sample),
                    "Varying public controls")
            declared[t] &= int(quiet(s.a)) | 2*quiet(s.b)
            for j, (voted, allow) in enumerate(row):
                acc = ports[2*t+j]
                acc[0] |= voted
                acc[1] |= not voted
                acc[2] &= allow
    return tuple(Port(*p) for p in ports), tuple(declared)


def profile(family, *, fine=False, local_enables=False):
    """Return A0, B0, A1, B1, ... for prescribed-marker tests or label compression."""
    require(type(fine) is type(local_enables) is bool, "Invalid placement options")
    return _summarize(tuple(family), fine, local_enables)[0]


def _join(row, side, widths, declared):
    speakers = listeners = base = 0
    for op, width in zip(row, widths, strict=True):
        vote = op.a if side == A else op.b
        if vote:
            speakers |= vote.speakers << base
            listeners |= vote.listeners << base
        base += width
    if declared & side:
        require(not speakers, "Violated a static silence declaration")
        return Quiet(listeners)
    return Vote(speakers, listeners)


@dataclass(frozen=True)
class Placement:
    families: tuple
    labels: tuple
    markers: tuple
    quiet: tuple
    alignment: int

    def select(self, *inputs):
        """Choose each participant's local TX. The public controls are already fixed."""
        require(len(inputs) == len(self.families) and
                all(natural(i) and i < len(f) for f, i in zip(self.families, inputs)),
                "Missing or invalid local input")
        choices = tuple(f[i] for f, i in zip(self.families, inputs))
        widths = tuple(p.sites for p in choices)
        slots = [Pulse()]*self.alignment
        for t, row in enumerate(zip(*(p.expanded() for p in choices), strict=True)):
            sample = 0
            for op in row:
                sample |= op.sample
            a, b = (_join(row, s, widths, self.quiet[t]) for s in (A, B))
            slots.append(Pulse(a, b, sample, BOTH ^ self.markers[t]))
        return Program(sum(widths), tuple(slots))


def place(*families, fine=False, local_enables=False):
    """One common duration. Preserve the two bills and every sampled bit from cold.

    Keep full detector timing with fine=True. Otherwise B6 and B7 are equivalent.
    A leading silent slot may be required by Program's stronger entry contract.
    """
    require(families and type(fine) is type(local_enables) is bool, "Invalid placement")
    members = tuple(tuple(f) for f in families)
    labels = declared = None
    for family in members:
        ports, quiet_times = _summarize(family, fine, local_enables)
        if labels is None:
            labels = [v.label() for v in ports]
            declared = list(quiet_times)
            continue
        require(len(declared) == len(quiet_times), "Different durations")
        for i, port in enumerate(ports):
            key = port.label()
            merged = combine(labels[i], key)
            require(merged is not None,
                    f"Conflict at slot {i//2} {'AB'[i%2]} between labels {labels[i]} and {key}")
            labels[i] = merged
        for t, flags in enumerate(quiet_times):
            declared[t] &= flags

    markers = tuple(sum(side for j, side in enumerate((A, B))
                        if LABELS[labels[2*t+j]].allow & RENEW)
                    for t in range(len(declared)))
    # A public slot must be ordered until after a declared quiet A.
    # A cold prefix preserves all ready sites and both bills.
    alignment = 0
    for keep, flags in zip(markers, declared, strict=True):
        if not (keep & A or flags & B):
            alignment = 1
            break
        if flags & A:
            break
    return Placement(members, tuple(labels), markers, tuple(declared), alignment)

def late(program):
    """Move an isolated A lane to B, including its reads and expiry decisions."""
    require(isinstance(program, Program) and
            all(isinstance(s, Pulse) and s.b is None and not (s.sample | s.expire) & B
                for s in program.slots), "Expected only A")
    return Program(program.sites, tuple(Pulse(b=s.a, sample=2*s.sample, expire=2*s.expire)
                                        for s in program.slots))


def lanes(left, right):
    """Run two independent A programs together, retiming the second.

    With retained markers, this works for all offers and listeners.
    Neither side's values enter placement. See Lane.direct. Use place()
    instead for programs with expiry and explicit families of allowed inputs.
    """
    require(isinstance(left, Program) and isinstance(right, Program) and
            len(left.slots) == len(right.slots), "Expected equal durations")
    require(all(isinstance(s, Pulse) and s.b is None and s.sample <= A and not s.expire
                for p in (left, right) for s in p.slots), "Need two A programs without expiry")
    widths = left.sites, right.sites
    slots = []
    for a, b in zip(left.slots, late(right).slots, strict=True):
        declared = int(quiet(a.a)) | 2*quiet(b.b)
        slots.append(Pulse(a.a, _join((a, b), B, widths, declared), a.sample | b.sample))
    return Program(sum(widths), tuple(slots))
