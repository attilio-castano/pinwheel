"""Compile a standing order, private ranks and selective listeners to duplex slots.

Apply each port's two-bit (offer, drop) program independently. Only the
reference model below the compiler has access to the roster as a sorted list.
Masks are integers, most significant bit first. Raw times use the slow clock.
"""

from dataclasses import dataclass
from typing import NamedTuple

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .arbitration import PERIOD
from .duplex import Action, Tape


class Balance(NamedTuple):
    relay: int       # hits, including the load
    detector: int    # unused, excluding the reserve

    @classmethod
    def read(cls, tape, dates):
        r, x = divmod(dates[0]-tape.period-4, 4)
        d, y = divmod(dates[1]-tape.clear-4, PERIOD)
        require(not (x or y) and 0 <= r <= tape.active and 0 <= d <= tape.active,
                "Invalid completion dates")
        return cls(tape.active-r, d)


def natural(x):
    return type(x) is int and x >= 0


def word(xs, n):
    return type(xs) is str and len(xs) == n and set(xs) <= set("01")


def bits(width):
    return (1 << j for j in reversed(range(width)))


@dataclass(frozen=True)
class Provider:
    key: int
    enabled: bool = True
    prefix: int = 0
    truth: str = ""  # optional answer at ranks 1..k and overflow

    def validate(self, d, k):
        require(natural(self.key) and self.key < 1 << d and type(self.enabled) is bool
                and natural(self.prefix) and self.prefix <= d, "Bad provider")
        require(self.truth == "" or (self.prefix == 0 and word(self.truth, k+1)),
                "A rank table needs k+1 bits and a global rank")

    def local(self, d, k):
        yield 1, int(not self.enabled)
        zeros = ((1 << (d-self.prefix))-1) & ~self.key
        first = 1 << (zeros.bit_length()-1) if zeros else 0
        for j in range(k):
            change = not self.truth or (j > 0 and self.truth[j] != self.truth[j-1])
            for x in bits(d):
                if self.key & x:
                    yield 2, 0
                else:
                    yield int(not (change and x == first)), 2
            yield 1, 1

    def read(self, balance):
        if not balance.detector:
            return 0
        v = balance.detector + 1 - balance.relay
        if not self.truth:
            return max(1, v)
        # The decoder only needs the seed, overflow and change count.
        t = self.truth[:-1]
        limit = sum(a != b for a, b in zip(t, t[1:]))
        return int(self.truth[-1]) if v > limit else int(self.truth[0]) ^ (v & 1)

    def expect(self, d, winners):
        if not self.enabled:
            return 0
        r = d-self.prefix
        rank = 1 + sum(y > self.key and y >> r == self.key >> r for y in winners)
        return int(self.truth[rank-1]) if self.truth else rank


class Query(NamedTuple):
    test: int
    drive: int
    stop: int = 0


def observe(queries, d):
    yield 1, 0
    for test, drive, stop in queries:
        for x in bits(d):
            yield int(bool(drive & x)), 2*int(bool(test & x)) + int(bool(stop & x))
        yield 0, 0


def cover(d, k):
    yield 1, 0
    for _ in range(k):
        for _ in range(d):
            yield 1, 0
        yield 0, 0


def column(local, keep):
    a = b = early = late = 0
    for i, (offer, drop) in enumerate(local):
        mask = 1 << i
        if offer == 1:
            a |= mask
        if offer == 2:
            b |= mask
        if drop & 1:
            early |= mask
        if drop & 2:
            late |= mask
    return Action(a, b, early, late, keep)


@dataclass(frozen=True)
class Contest:
    width: int
    rounds: int
    providers: tuple
    listeners: tuple = ()
    policy: str = ""    # by number of selected classes, default asks for all k
    covered: bool = True

    def __post_init__(self):
        d, k = self.width, self.rounds
        require(natural(d) and natural(k) and d <= MAX_BITS and
                8*(1+k*(d+1))+13 <= MAX_BITS, "Bad contest dimensions")
        require(type(self.covered) is bool and type(self.providers) is tuple and
                type(self.listeners) is tuple and (self.providers or self.covered) and
                (not self.listeners or self.covered), "The listener interface requires a cover")
        require(self.policy == "" or word(self.policy, k+1), "Invalid count policy")
        for p in self.providers:
            require(isinstance(p, Provider), "Unknown provider")
            p.validate(d, k)
        for listener in self.listeners:
            require(type(listener) is tuple and len(listener) == k and
                    all(isinstance(q, Query) and all(natural(x) and x < 1 << d for x in q)
                        for q in listener), "Invalid listener queries")

    def tape(self):
        d, k = self.width, self.rounds
        programs = [p.local(d, k) for p in self.providers]
        programs += [observe(qs, d) for qs in self.listeners]
        if self.covered:
            programs.append(cover(d, k))
        keep = (3,)+((3,)*d+(1,))*k
        grid = zip(*programs, strict=True)
        actions = tuple(column(v, m) for v, m in zip(grid, keep, strict=True))
        select = (3,)+((0,)*d+(1,))*k
        table = "0"*(d*k)+(self.policy or "0"*k+"1")
        # Address N is unreachable, but is physically present in the table.
        return Tape(len(programs), actions, select, table+"0")

    def public(self, votes):
        d, k = self.width, self.rounds
        require(len(votes) == k*(d+1)+2 and votes[0] == 1 and votes[-1] == 0,
                "Wrong public framing")
        out = []
        for j in range(k):
            row = 1+j*(d+1)
            win = votes[row+d]
            value = 0
            for x in votes[row:row+d]:
                require(x in range(4) and (not self.covered or x & 1), "Missing A cover")
                value = 2*value + (x >> 1)
            require(win in (0, 1) and (win or value == 0), "Bad retirement")
            if win:
                require(j == len(out) and (not out or value < out[-1]), "Unsorted prefix")
                out.append(value)
        return tuple(out)

    def check(self, tape, trace, marker_lag=0):
        count = trace.check(tape, marker_lag)
        d, k = self.width, self.rounds
        roster = sorted({p.key for p in self.providers if p.enabled}, reverse=True)
        winners = tuple(roster[:k])
        votes = tuple(trace.bus[j+4]+2*trace.bus[j+6] for j in range(0, tape.period, PERIOD))
        require(self.public(votes) == winners and count == d*k+len(winners),
                "Incorrect order or count")
        policy = self.policy or "0"*k+"1"
        require(trace.answer == int(policy[len(winners)]), "Incorrect count policy")
        read = tuple(Balance.read(tape, dates) for dates in trace.dates)
        want = tuple(provider_cost(p, d, winners) for p in self.providers)
        want += tuple(listener_cost(qs, d, winners) for qs in self.listeners)
        if self.covered:
            want += (Balance(1+d*k, tape.active),)
        require(read == want, f"Guard balances {read} vs {want}")
        stop = len(self.providers)
        private = tuple(p.read(r) for p, r in zip(self.providers, read[:stop], strict=True))
        require(private == tuple(p.expect(d, winners) for p in self.providers),
                "Incorrect local answer")
        return winners, private, read[stop:stop+len(self.listeners)]


def provider_cost(p, d, winners):
    if not p.enabled:
        return Balance(1, 0)
    charges = reached = 1
    for j, y in enumerate(winners):
        diff = p.key ^ y
        live = d if not diff else d+1-diff.bit_length()
        # Count through the first differing bit. A leading all-ones
        # sequence also covers the all-ones local suffix exception.
        prefix = p.key >> (d-live)
        zeros = (1 << max(0, live-p.prefix))-1
        mark = not p.truth or (j > 0 and p.truth[j-1] != p.truth[j])
        charges += live - int(mark and prefix & zeros != zeros)
        reached += live
        if p.key == y:
            charges += 1
            break
    return Balance(charges, reached)


class Result(NamedTuple):
    passed: bool
    paid: int
    unspent: int

    def link(self, more):
        if not self.passed:
            return self
        return Result(more.passed, self.paid+more.paid, self.unspent+more.unspent)

    @property
    def balance(self):
        return Balance(1+self.paid, 1+self.unspent)


def receipt(q, d, winner):
    """First event, MSB first. On a tie D comes before the selected high."""
    high = (winner & q.test).bit_length()
    stop = q.stop.bit_length()
    failed = bool(stop and stop >= high)
    first = max(high, stop)
    paid = (q.drive >> max(0, first-1)).bit_count()
    return Result(not failed, paid, d+1-first-int(failed))


def listener_result(queries, d, winners):
    r = Result(True, 0, 0)
    for j, q in enumerate(queries):
        y = winners[j] if j < len(winners) else 0
        r = r.link(receipt(q, d, y))
        if not r.passed:
            break
    return r


def listener_cost(queries, d, winners):
    return listener_result(queries, d, winners).balance
