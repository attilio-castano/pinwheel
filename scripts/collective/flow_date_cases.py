"""Cold programs for dates, detector exits and repeated vote handoffs.

Each function constructs a fixed experiment. Inputs only change local
counts or TX bits. No program here looks up an intermediate answer.
"""
from .admissions import Jobs
from .flow import Program, Slot, Vote
from .flow_cover import Pair, first_gap
from .flow_date_attach import Exit
from .flow_date_clock import Schedule, Timing
from .flow_date_table import Specification
from .flow_dates import Date, Gap, first_free
from .flow_return import Directory, Handoff, Window, query
from .flow_return_install import Delays


def full(s):
    """Delay every arm of every net to the limit used by the proof."""
    c = s.clock
    return {k: c.tail if k[0] == len(s.units)-1 else c.hop for k in s.edges}


def permutation(size=64):
    """One offer per owner. Are all slots covered exactly once?"""
    root = first_free(*(Date(f"offer{j}", size-1) for j in range(size)))
    c = Timing(12, 5, 5, 1)
    return Schedule(c.layout(root), size, c)


def offers(damage, size=64):
    return {f"offer{j}": 6 if damage and j == 2 else j for j in range(size)}


def colors(depth=48, *, reuse=True):
    """First-fit coloring of a path with edges also to the second predecessor."""
    a, b = Date("x", 2), Date("y", 2)
    for _ in range(2, depth):
        a, b = b, first_free(a, b)
    c = Timing(12, 5, 2)
    return Schedule(c.layout(b, reuse=reuse), 2, c)


def table():
    """One unit of delay is necessary to distinguish input dates 1 and 2."""
    d = Specification((Date("channel", 2),), (((0,), 1), ((1,), 1), ((2,), 0)))
    return d, Schedule(Timing().layout(d.compile()), 1)


def overlong():
    """Only the edges on one rising chain are late, one tick each."""
    node = Date("start", 0)
    for j in range(6):
        node = first_free(*range(j), node)
    c = Timing(12, 5, 0)
    s = Schedule(c.layout(node), 6, c)
    return s, {k: 1 for k in s.edges if isinstance(s.units[k[0]].term, (Date, Gap))}


def equal(x, y):
    """Read two detector dates. Spend a second pad and two more pulse rows on x."""
    p = Program(2, (Slot(Vote(3, x+2*y)),))
    src = Exit(p, (("a", 0), ("b", 1)))
    a, b = src.date("a"), src.date("b")
    return src, src.schedule(first_free(a, first_free(a, b)), 2)


def shifts(bit):
    """The first provider changes only its request for job two."""
    a = Jobs((0, 0, 0, 0, 4, 16), 0b110001 | (bit << 2))
    b = Jobs((0, 1, 2, 4, 8, 16), 0b111110)
    return Pair(a, b)


def exact(bit):
    left = Jobs((0, 0, 0, 0, 0, 4), 0b110001 | (bit << 2))
    src = Pair(left, shifts(bit).right).remembered()
    return src, src.schedule(first_gap(src), 7)


def forward(pair, keep=False, window=Window()):
    src, skip = pair.gap(keep=keep)
    return Handoff(src, pair.n+1, skip=skip, window=window)


def duty(bit, *, keep=False):
    job = forward(shifts(bit), keep)
    book = Directory(3, (3, 0, 6, 7, 4, 2, 0))
    crew = book.choose(job)
    return crew, query(crew.rows, 2)


def last(port, clock=1):
    """Take both joins to the limit. Spend one tick on either clock or reply."""
    return tuple(Delays((8,)*len(p.source.bindings), clock, 1-clock) for p in port.pipeline())


def unused():
    p = forward(Pair(Jobs((0,), 1), Jobs((0,), 0)))
    return p, query(p.rows, 2)
