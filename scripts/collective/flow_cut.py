"""Certify a program of early votes against one greedy pass.

Return either the unique graph or a counterexample involving at most
three jobs. FlowCutOrder.lean gives the complete static test. Disallow
extra sites, B offers, samples and expiry at this interface.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .admissions import Jobs
from .flow import Program, Slot
from .flow_four import bits
from .flow_repair import priority
from .flow_route import unmetered


@dataclass(frozen=True)
class Failure:
    requests: int
    job: int
    reason: str


def positions(m):
    return (v.bit_length()-1 for v in bits(m))


def infer(p, expected=None):
    """The lower endpoint must win first. Earlier contacts constrain later ones.

    Supply expected rows to check a particular graph. On an edge failure
    the pair distinguishes it from the inferred one.

    On a triple failure the witness is against the only graph consistent
    with all pair observations. Self and reverse failures defeat any graph.
    """
    require(isinstance(p, Program) and all(
        isinstance(v, Slot) and not (v.b or v.expire or v.sample) for v in p.slots),
        "Expected only unsampled early cuts")
    if expected is not None:
        require(Jobs(expected, 0).n == p.sites, "Wrong graph size")
    rows = [0]*p.sites
    first = {}
    for t, s in enumerate(p.slots):
        if s.a is None:
            continue
        a, d = s.a.speakers, s.a.listeners
        same = a & d
        if same:
            i = next(positions(same))
            return Failure(1 << i, i, "self")
        for j in positions(d):
            for i in positions(a):
                if i > j:
                    if (i, j) not in first:
                        return Failure(1 << j | 1 << i, j, "reverse")
                else:
                    first.setdefault((j, i), t)
                    rows[j] |= 1 << i
    if expected is not None:
        for j, goal in enumerate(expected):
            if diff := goal ^ rows[j]:
                return Failure(1 << j | (diff & -diff), j, "edge")
    for (j, i), t in first.items():
        for k in positions(rows[i] & ~rows[j]):
            if t < first[i, k]:
                return Failure(1 << j | 1 << i | 1 << k, j, "shortcut")
    return tuple(rows)


def fuse(*graphs):
    """Try to replace consecutive public priority passes by a single pass.

    Keep the whole direct register. Reprice the result, including dates.
    """
    require(graphs, "Missing priority passes")
    n = len(graphs[0])
    require(all(len(g) == n for g in graphs), "Different graph sizes")
    w = Program(n, tuple(slot for g in graphs for slot in unmetered(priority(g, n)).slots))
    rows = infer(w)
    return rows if isinstance(rows, Failure) else unmetered(priority(rows, n))
