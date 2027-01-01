"""A port may require, compete or wait on each row of a single tape.

All indices start at zero. Site 0 is a permanent cover. Integers on a
row are read most significant bit first. Only a requirement drops the
low (stop) bit from its mask. See OpportunitySite.lean for the local program.
"""

from dataclasses import dataclass
from typing import NamedTuple

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .arbitration import PERIOD
from .duplex import Tape
from .standings import Balance, Provider, bits, column, natural, word


@dataclass(frozen=True)
class Bid:
    key: int


@dataclass(frozen=True)
class Need:
    mask: int


@dataclass(frozen=True)
class Wait:
    pass


IDLE = Wait()


@dataclass(frozen=True)
class Round:
    width: int
    roles: tuple
    select: bool = False

    def __post_init__(self):
        d = self.width
        require(natural(d) and d < MAX_BITS and type(self.roles) is tuple and
                type(self.select) is bool and (d or not self.select), "Invalid width or probe")
        for r in self.roles:
            if isinstance(r, Bid):
                require(natural(r.key) and r.key < (1 << d)-1, "Bid needs a zero")
            elif isinstance(r, Need):
                require(natural(r.mask) and r.mask.bit_length() < d, "Mask reaches stop")
            else:
                require(isinstance(r, Wait), "Unknown role")


def compile_job(d, role):
    if isinstance(role, Bid):
        # Use the existing first-zero rule with one local retirement.
        it = Provider(role.key).local(d, 1)
        next(it)  # load is shared by the whole program
        yield from it
        return
    if isinstance(role, Need):
        for j, x in enumerate(bits(d)):
            yield int(j != 0), 1 if x == 1 else 2*bool((role.mask << 1) & x)
    else:
        for _ in range(d):
            yield 1, 0
    yield 0, 0


def local(enabled, jobs):
    yield 1, int(not enabled)
    for d, role in jobs:
        yield from compile_job(d, role)


def visit(d, role, top):
    """Event oracle independent of the slot and phase transitions.

    Return eligibility, offers made and unused detector credits.
    A tie reaches retirement. A first mismatch or a successful test
    leaves the last credit unused at retirement instead.
    """
    if isinstance(role, Bid):
        diff = top ^ role.key
        if not diff:
            return False, d, d
        k = d+1-diff.bit_length()
        return True, k-1, k
    if isinstance(role, Need):
        first = (top & (role.mask << 1)).bit_length()
        return (True, d-first, d+1-first) if first else (False, d-1, d-1)
    return True, d, d+1


def decode(b):
    """One-based exit, zero for disabled, row count plus one if still live."""
    return b.detector+1-b.relay


class Result(NamedTuple):
    winners: tuple
    bills: tuple
    exit: tuple
    count: int


@dataclass(frozen=True)
class Program:
    enabled: tuple
    rows: tuple
    policy: str  # indexed by number of selected high final bits, including zero

    def __post_init__(self):
        require(type(self.enabled) is tuple and self.enabled and self.enabled[0] and
                all(type(b) is bool for b in self.enabled), "Invalid load or missing cover")
        require(type(self.rows) is tuple and all(
            isinstance(r, Round) and len(r.roles) == len(self.enabled) and r.roles[0] == IDLE
            for r in self.rows), "Each row needs the same sites and an idle cover")
        require(word(self.policy, self.questions+1), "Invalid count policy")
        require(8*self.slots+13 <= MAX_BITS, "Private stream too long")

    @property
    def questions(self):
        return sum(r.select for r in self.rows)

    @property
    def slots(self):
        return 1 + sum(r.width+1 for r in self.rows)

    def site(self, i):
        return local(self.enabled[i], ((r.width, r.roles[i]) for r in self.rows))

    def tape(self):
        q = len(self.enabled)
        grid = zip(*(self.site(i) for i in range(q)), strict=True)
        keep = [3]
        select = [0]
        for r in self.rows:
            keep.extend([3]*r.width + [1])
            select.extend([0]*(r.width+1))
            if r.select:
                select[-2] = 2
        return Tape(q, tuple(column(a, k) for a, k in zip(grid, keep, strict=True)),
                    tuple(select), "0"*(self.slots-self.questions)+self.policy)

    def oracle(self):
        active = {i for i, b in enumerate(self.enabled) if b}
        exits = [len(self.rows)+1 if b else 0 for b in self.enabled]
        bills = [Balance(1, int(b)) for b in self.enabled]
        winners = []
        count = 0
        for j, r in enumerate(self.rows):
            top = max((r.roles[i].key for i in active if isinstance(r.roles[i], Bid)), default=None)
            winners.append(top)
            count += int(r.select and bool((top or 0) & 1))
            for i in tuple(active):
                live, paid, left = visit(r.width, r.roles[i], top or 0)
                a, b = bills[i]
                bills[i] = Balance(a+paid, b+left)
                if not live:
                    exits[i] = j+1
                    active.remove(i)
        require(tuple(map(decode, bills)) == tuple(exits), "Oracle imbalance")
        return Result(tuple(winners), tuple(bills), tuple(exits), count)

    def votes(self, winners):
        yield 1
        for r, top in zip(self.rows, winners, strict=True):
            for x in bits(r.width):
                yield 1 + 2*bool((top or 0) & x)
            yield int(top is not None)
        yield 0

    def check(self, tape, trace, lag=0):
        count = trace.check(tape, lag)
        want = self.oracle()
        votes = tuple(trace.bus[j+4]+2*trace.bus[j+6] for j in range(0, tape.period, PERIOD))
        require(votes == tuple(self.votes(want.winners)), "Wrong comparison or retirement")
        require(count == self.slots-self.questions+want.count and
                trace.answer == int(self.policy[want.count]), "Wrong policy")
        read = tuple(Balance.read(tape, d) for d in trace.dates)
        require(read == want.bills and tuple(map(decode, read)) == want.exit, "Wrong private clocks")
        return want
