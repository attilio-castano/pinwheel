"""Passive observations of an existing split program, with no extra slots.

    p = events((0, 1, 1, 0), (1, 0, 1))
    # Only event positions 0 and 2 are needed, in this order.
    extended = record(p, ((B, 0), (B, 2)))
    # Now use those two sites as sources, starting at p.sites.
    assert extended.report().finish.ready(extended.group) >> p.sites == 3

The input program owns every vote, marker and sample. Each new site
starts ready. Lowering still pays for its TX stream, guards and wiring.
See FlowTap, FlowHorizonEntry and FlowHorizonTap.
"""

from dataclasses import replace

from streaming_wire_cases import require

from .flow import A, B, BOTH, Ballot, Program, Quiet, Slot, Vote, natural, quiet


def _listeners(vote, mask):
    if not mask:
        return vote
    if quiet(vote):
        return Quiet(mask | (vote.listeners if vote else 0))
    return replace(vote, listeners=vote.listeners | mask)


def tap(p, listeners, *, local_enables=False):
    """Add one new site per stream. Each stream gives 0, A, B or BOTH per slot.

    The scope of a Ballot is the old group. It needs a locally known enable
    to expand on split wires, exactly as for Program.split().
    """
    require(isinstance(p, Program) and type(local_enables) is bool, "Bad source")
    require(local_enables or all(not isinstance(s, Ballot) for s in p.slots),
            "Expanding ballots needs local enables")
    streams = tuple(tuple(s) for s in listeners)
    require(all(len(s) == len(p.slots) and all(natural(b) and b <= BOTH for b in s)
                for s in streams), "Provide all listening times")
    sites = p.sites+len(streams)
    return _place(p, streams, range(p.sites, sites), sites)


def _place(p, streams, assignment, sites):
    slots = []
    for j, op in enumerate(p.expanded()):
        a = b = 0
        for i, s in zip(assignment, streams, strict=True):
            if s[j] & A:
                a |= 1 << i
            if s[j] & B:
                b |= 1 << i
        slots.append(replace(op, a=_listeners(op.a, a), b=_listeners(op.b, b)))
    return Program(sites, tuple(slots))


def events(marks, flags):
    """Two senders. A at every mark, B at every flag. Last slot has no B."""
    marks, flags = tuple(marks), tuple(flags)
    require(len(flags)+1 == len(marks) and all(natural(x) and x < 2 for x in marks+flags),
            "Need one more mark than flag")
    return Program(2, tuple(Slot(a=Vote(a), b=Vote(2*b)) for a, b in zip(marks[:-1], flags,
                                                                       strict=True)) +
                   (Slot(a=Vote(marks[-1]), expire=B),))


def fields(t):
    """All t marks followed by t-1 data bits, exactly as in Horizon.ports."""
    require(natural(t), "Bad frame size")
    return tuple((side, j) for side in (A, B) for j in range(t-int(side == B)))


def listener(t, side, j):
    """A mark at j, or the eligibility of j for retry."""
    require(natural(t) and natural(side) and side in (A, B) and natural(j)
            and j < t-int(side == B), "Unknown field")
    if side == A:
        return (0,)*j+(A,)+(0,)*(t-j-1)
    return (0,)*j+(B,)+(A,)*(t-j-1)


def record(p, positions=None, *, local_enables=False):
    """An A field is ready iff A was absent. B is ready iff flagged or uncommitted.

    Give (side, index) pairs, optionally repeated, or request the full log.
    A positive A commits all strictly earlier positions.
    """
    require(isinstance(p, Program), "Bad source")
    t = len(p.slots)
    for j, op in enumerate(p.expanded()):
        last = j == t-1
        require(op.expire == (B if last else 0) and (not last or quiet(op.b)),
                "Keep both until a final silent B release")
    if positions is None:
        positions = fields(t)
    return tap(p, (listener(t, side, j) for side, j in positions), local_enables=local_enables)


def snapshot(votes):
    """Largest marked index and every B flag strictly before that mark.

    A blank is None. The return value gives the complete prefix as a tuple
    of vote pairs. Its length is the last marked index, including zero.
    """
    votes = tuple(votes)
    require(all(natural(v) and v <= BOTH for v in votes), "Bad vote")
    for j in reversed(range(len(votes))):
        if votes[j] & A:
            return votes[:j]
    return None


def decode(t, ready):
    """Read the output register alone. Reject patterns outside the code."""
    require(natural(t) and natural(ready) and ready.bit_length() <= t+max(0, t-1),
            "Bad record")
    marks = ((1 << t)-1) & ~ready
    flags = ready >> t
    length = max(0, marks.bit_length()-1)
    require((flags | ((1 << length)-1)) == (1 << max(0, t-1))-1, "Unreachable data")
    if not marks:
        return None
    return tuple((marks >> i & 1)+2*(flags >> i & 1) for i in range(length))
