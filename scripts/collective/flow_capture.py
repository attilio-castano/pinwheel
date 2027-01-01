"""Load and read arbitrary phase registers. See FlowPhaseSession.lean.

A program has n original sites, n first copies and n second copies,
then optionally a dedicated pilot. The source mask is the low n bits.
A full session is an ordinary checked stage with direct output. Do not
interpret an isolated portion of a sweep as a three-state program.
"""
from streaming_wire_cases import require

from .flow import A, B, Program, Pulse, Slot, Vote, natural
from .flow_register import mask
from .flow_stage import Register, Stage

PHASES = (0, 4, 5, 6, 7)


def encode(phases):
    """Three columns in little-endian order. Zero denotes a held site."""
    n = len(phases)
    require(n and all(natural(i) and i in PHASES for i in phases), "Invalid phase register")
    return sum(({0: 6, 4: 0, 5: 1, 6: 4, 7: 4}[z] >> k & 1) << (k*n+j)
               for j, z in enumerate(phases) for k in range(3))


def paint(sites, phases, *, common=False):
    """All other sites start and finish ready. Common final listener for 4 and 5."""
    require(natural(sites) and sites >= len(phases) > 0 and type(common) is bool and
            all(natural(t) and t in PHASES for t in phases), "Bad paint")

    def where(*states):
        return sum(1 << i for i, t in enumerate(phases) if t in states)

    group = mask(sites)
    early = where(4, 5) if common else where(4)
    return Program(sites, (Slot(a=Vote(group, where(5))),
                           Slot(b=Vote(group, where(6, 7))),
                           Slot(a=Vote(group, early))))


def read(n, pilot):
    """Pulse list inside a phase-sensitive block. Each sweep visits every job once."""
    low = mask(n)
    old, now = low << n, low << (2*n)
    data = mask(3*n)
    extra = int(pilot) << (3*n)
    for second in (False, True):
        for i in range(n):
            listeners = ((1 << n) | (int(second) << (2*n))) << i
            yield Slot(Vote(extra or 1 << (2*n+i)), Vote(1 << i, listeners))
        if not second:
            yield Slot(Vote(extra or now, old), expire=B)
    yield Pulse(b=Vote(extra or now), expire=A)
    yield Slot(Vote(extra or data, data), expire=B)


def session(phases, wait=0, *, pilot=False, common=False):
    """All sites initially ready, including the optional pilot."""
    n = len(phases)
    require(natural(wait) and type(pilot) is bool, "Invalid pilot or wait")
    p = paint(3*n+int(pilot), phases, common=common)
    store = Slot(Vote(p.group))
    full = Program(p.sites, p.slots + (store,)*wait + tuple(read(n, pilot)))
    return Stage(Register(), full, Register(mask(3*n)))

# Two-site reader. The source is the low bit, the receiver the high bit.
# A is guaranteed in the first slot. Its renewal bit can be left enabled.
PAIR = (Slot(Vote(2), Vote(1, 2), expire=B),
        Pulse(Vote(1, 3), Vote(2), expire=A | B),
        Slot(Vote(1, 2), expire=B))


def two(z, wait=0):
    """Read any phase into two bits. Low = early, high = ready or phase 5."""
    require(natural(wait), "Bad wait")
    p = paint(2, (z,))
    return Stage(Register(), Program(2, p.slots + (Slot(Vote(3)),)*wait + PAIR), Register(3))


def delayed(bit, wait=0):
    """Change just one listener bit. Select the last A vote, leaving both bits."""
    require(type(bit) is bool and natural(wait), "Invalid message")
    write = (Slot(b=Vote(2, int(bit))), Slot(a=Vote(2, 1)),
             Slot(expire=B), Slot(a=Vote(2, 1)))
    p = Program(2, write + (Slot(Vote(3)),)*wait)
    s = Program(2, p.slots + PAIR[:2] + (Slot(Vote(1, 2), sample=A, expire=B),))
    return Stage(Register(), s, Register(3))
