"""Four commands on a roster X with a waiting list L inside X.

A bit is present iff off A. A member on B is waiting. Each boundary
takes L empty. This is a sublanguage of flow.Program. See FlowFour,
FlowRosterState, FlowFourTable, FlowFourRead and FlowFlipGap.
"""

from dataclasses import dataclass
from enum import Enum, auto

from streaming_wire_cases import require

from .flow import A, B, Program, Slot, Vote, natural
from .flow_inplace import Edit, edits
from .flow_register import mask


@dataclass(frozen=True)
class Question:
    """If a free speaker answers, everybody waits. Otherwise nobody waits."""
    speakers: int
    sample: bool = False


@dataclass(frozen=True)
class Protect:
    """If a free speaker answers, all free nonspeakers wait."""
    speakers: int


class Global(Enum):
    WAKE = auto()     # All become members if no one is free. Keep the waiting list.
    RETIRE = auto()   # Only the waiting list remains.


WAKE, RETIRE = Global


def group(n):
    require(natural(n) and n > 0, "Expected a nonempty group")
    return mask(n)


def member(n, i):
    require(natural(i) and i < n, "Unknown site")
    return 1 << i


def lower(n, commands):
    """One slot per command, no implicit samples, resets or schedule changes."""
    u = group(n)

    def emit(cmd):
        if cmd is WAKE:
            return Slot(a=Vote(u), expire=A)
        if cmd is RETIRE:
            return Slot(a=Vote(u, u))
        require(isinstance(cmd, (Question, Protect)) and natural(cmd.speakers) and
                cmd.speakers <= u, "Invalid command or mask")
        if isinstance(cmd, Question):
            require(type(cmd.sample) is bool, "Invalid sample")
            return Slot(b=Vote(cmd.speakers, u), expire=B, sample=B if cmd.sample else 0)
        return Slot(b=Vote(cmd.speakers, u ^ cmd.speakers))
    return Program(n, tuple(map(emit, commands)))


def send(u, y):
    return (Protect(u ^ y), RETIRE, Question(0))


def load(n, x):
    """Five fixed positions. Site i chooses two bits from x_i alone."""
    u = group(n)
    require(natural(x) and x <= u, "Bad input")
    return (Question(u ^ x), Question(u)) + send(u, x)


def read(n, i):
    """Count membership of i and restore all data."""
    return (Question(member(n, i), sample=True), Question(0))


def reset(n, y):
    """Exactly five slots for a mixed target. This also handles empty and full."""
    u = group(n)
    require(natural(y) and y <= u, "Bad target")
    return (RETIRE, WAKE) if y == u else (RETIRE, WAKE) + send(u, y)


def bits(y):
    require(natural(y), "Invalid mask")
    while y:
        bit = y & -y
        yield bit
        y ^= bit


def all_of(u, y):
    return tuple(q for a in bits(y) for q in (Question(a), Question(u)))


def condition(u, y):
    return (Question(u ^ y),) + all_of(u, y)


def turn(n, y):
    """Cycle empty → full → y → empty. A swap if y is empty."""
    u = group(n)
    require(natural(y) and y < u, "Need a proper subset")
    return all_of(u, u) + (Question(u), WAKE) + condition(u, y) + send(u, y)


def star(n, y):
    if y == group(n):
        return ()
    return (turn(n, y) if y else ()) + turn(n, 0)


def code(n, e):
    """Transport the destination as well as the source, also on a collapse."""
    u = group(n)
    require(isinstance(e, Edit) and max(e.a, e.b) <= u, "Invalid edit")
    before = star(n, e.a)
    y = Edit(u, e.a).apply(e.b)
    center = () if y == u else all_of(u, u) + send(u, y) if e.merge else star(n, y)
    return before + center + before


def table(n, values):
    """Implement the entire map. Prefer code(n, edit) for one sparse change."""
    return tuple(q for e in edits(n, values) for q in code(n, e))


def program(n, x, tables, i):
    commands = (q for values in tables for q in table(n, values))
    return lower(n, load(n, x) + tuple(commands) + read(n, i))


def controlled(n, j, i):
    """Flip site i exactly when j is absent. One independent listener in slot 6."""
    u = group(n)
    a, b = member(n, j), member(n, i)
    require(a != b, "Pick two distinct sites")
    prefix = (Question(a), Question(b), Question(u), Protect(b), WAKE)
    single = Program(n, (Slot(b=Vote(a, b)),))
    return lower(n, prefix) + single + lower(n, (RETIRE, Question(0)))
