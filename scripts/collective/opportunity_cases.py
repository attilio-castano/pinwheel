"""Mixed roles, a price test at the limit and a queue with one local edit."""

from dataclasses import replace

from .dispatch import Dispatch, Gate
from .opportunities import IDLE, Bid, Need, Program, Round
from .summons import Alphabet


def mixed():
    # Each column is an independent port. Site 3 fails with an empty
    # mask, so its later bid is ignored. Everyone waits at the last row.
    return Program((True, True, True, True, True, False), (
        Round(3, (IDLE, Bid(4), Need(2), Need(0), Bid(2), Bid(6))),
        Round(2, (IDLE, IDLE, Bid(1), Bid(2), Need(0), Need(1)), True),
        Round(0, (IDLE,)*6),
    ), "01")


def tie():
    return Program((True,)*4, (
        Round(3, (IDLE, Bid(5), Bid(5), Need(1)), True),
        Round(1, (IDLE, Bid(0), Bid(0), Need(0))),
    ), "01")


def demo():
    return Dispatch(3, ((7, 2, 7, 4), (7, 4, 4, 0), (5, 5, 5, 6), (7, 7, 7, 7)),
                    (7, None, 8, 6), (Gate(3, 5, (None, 4, 1, 2)),),
                    (True,)*4, (True, False, True, True), "0010")


def small():
    yield "idle", Dispatch(1, (), (), (), (), (), "1")
    yield "outside", Dispatch(2, (), (None, 0), (), (), (True, True), "010")
    yield "budget", Dispatch(1, ((0, 1), (1, 0), (0, 0)), (2, 0),
                             (Gate(0, 0, (None, 0, None)),), (True, True, False),
                             (False, True), "01")
    yield "jobs", demo()
    yield "all", replace(demo(), select=(True,)*4, policy="00010")


def fleet_names():
    """400 distinct names from the 405 possible rank-four signatures.

    Vehicle 0 also has the option to cover the *unused* alias. Thus even
    with that extra permission every enrolled name still isolates its owner.
    """
    space = Alphabet((3,)*5, 4)
    owner = (1, 0, 1, 1, 1)
    alias = (2, 0, 1, 1, 1)
    others = sorted(t for t in space.layer() if t not in (owner, alias))
    return space, (owner, *others[:399])


def cascade(extra=False, *, singleton=None):
    """Only site 1 (vehicle 0) can elect to accept a second letter.

    The initial publisher offers letters 2 and 3. All other publishers
    offer all letters. Jobs 0 to 6 value their own vehicle most and the
    next one second. Only vehicle 7 can staff the last job.
    """
    a, names = fleet_names()
    signals = (6, 7, 7, 7, 7) if singleton is None else a.publication(names[singleton])
    gates = a.invite(names, signals)
    if extra:
        gates = (replace(gates[0], tests=(3,)+gates[0].tests[1:]),)+gates[1:]

    def score(i, j):
        if i == j:
            return 65535
        if i == j+1 and j < 7:
            return 32768
        return (31337*i+701*j+807) % 32768

    return Dispatch(16, tuple(tuple(score(i, j) for j in range(8)) for i in range(400)),
                    (32768,)*8, gates, (True,)*400, (False,)*7+(True,), "01")
