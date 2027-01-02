"""Lower the same table edits with independently chosen masks (FlowCoreTable).

All instructions have at most one active side. The Four compiler can be
used directly when coupling listeners to speakers is the desired constraint.
"""

from streaming_wire_cases import require

from . import flow_four as four
from .flow import B, Program, Slot, Vote, natural
from .flow_inplace import Edit, edits
from .flow_register import load, probe
from .flow_screen import isolate


def identify(n):
    """Exactly full, removing all A fillers. The payment may change."""
    src = isolate(n, four.group(n))
    return tuple(Slot(b=s.b, expire=B) for s in src.slots)


def close(u, d):
    return (Slot(a=Vote(u, d)), Slot(expire=B))


def turn(n, y):
    u = four.group(n)
    require(natural(y) and y < u, "Need a proper subset")
    commands = (four.Question(u), four.WAKE) + four.condition(u, y) + (four.Protect(u ^ y),)
    return identify(n) + four.lower(n, commands).slots + close(u, u)


def star(n, y):
    if y == four.group(n):
        return ()
    return (turn(n, y) if y else ()) + turn(n, 0)


def code(n, e):
    u = four.group(n)
    require(isinstance(e, Edit) and max(e.a, e.b) <= u, "Invalid edit")
    before = star(n, e.a)
    y = Edit(u, e.a).apply(e.b)
    center = identify(n) + close(u, u ^ y) if e.merge else star(n, y)
    return before + center + before


def table(n, values):
    return tuple(slot for e in edits(n, values) for slot in code(n, e))


def program(n, x, tables, i):
    body = tuple(slot for values in tables for slot in table(n, values))
    return Program(n, (load(n, n, x),) + body + (probe(n, i),))
