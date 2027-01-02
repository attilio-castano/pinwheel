"""Run a stage on selected sites. Keep intermediate decisions off the meter.

    q = Queue(2, (0, 1), (0, 1))
    p = handoff(q.program(), (0, 1), (3, 2, 1, 0), 1)
    answer = p.split("10")

The last call loads nothing. The previous register *is* the new input.
"""
from dataclasses import replace

from streaming_wire_cases import require

from .flow import Ballot, Program, natural, quiet, Quiet, Vote
from .flow_binary import Clock


def unmetered(p):
    """Use every vote internally. Discard all sampled questions."""
    return Program(p.sites, tuple(replace(s, sample=False if isinstance(s, Ballot) else 0)
                                  if s.sample else s for s in p.slots))


def on(p, sites, mapping, *, local_enables=False):
    """Inject local site i into mapping[i]. All others are silent and deaf.

    Ready outsiders stay ready. Existing holds on outsiders can expire or
    change phase because the vote and renewal wires are still shared.
    """
    mapping = tuple(mapping)
    require(natural(sites) and len(mapping) == p.sites and
            all(natural(i) and i < sites for i in mapping) and len(set(mapping)) == p.sites,
            "Need one distinct destination per site")
    require(type(local_enables) is bool and
            (local_enables or all(not isinstance(s, Ballot) for s in p.slots)),
            "Need local enables to restrict ballots")
    if mapping == tuple(range(p.sites)):
        return Program(sites, tuple(p.expanded()))

    def move(m):
        return sum(1 << j for i, j in enumerate(mapping) if m >> i & 1)

    def vote(v):
        if v is None:
            return None
        if quiet(v):
            return Quiet(move(v.listeners))
        return Vote(move(v.speakers), move(v.listeners))
    return Program(sites, tuple(replace(s, a=vote(s.a), b=vote(s.b)) for s in p.expanded()))


def handoff(p, inputs, values, bit):
    """Assume ready/early register inputs. The fixed suffix returns the selected bit via '10'.

    Active-low observation. No controller reads or rewrites an intermediate
    value. All earlier samples are removed, leaving their decisions in place.
    """
    inputs = tuple(inputs)
    bank = Clock(len(inputs))
    require(natural(bit) and bit < bank.n, "Sample outside table")
    tail = bank.table(values, frames=bank.limit) + bank.observe(1 << bit)
    return unmetered(p) + on(tail, p.sites, inputs)
