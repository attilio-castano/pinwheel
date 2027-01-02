"""Dispatch without collecting a table of scores.

Site order is cover, vehicles, invitation desks, then job desks.
The last bit of a marked job is occupancy, including outside bookings.
At unmarked jobs even this bit can be omitted. A price r admits scores
at least r. None denotes a prebooking, never a missing price.
"""

from dataclasses import dataclass

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .opportunities import IDLE, Bid, Need, Program, Round
from .standings import natural, word


@dataclass(frozen=True)
class Gate:
    width: int
    signal: int
    tests: tuple  # None means wait, zero is an impossible requirement

    def __post_init__(self):
        require(natural(self.width) and self.width < MAX_BITS and natural(self.signal) and
                self.signal.bit_length() <= self.width and type(self.tests) is tuple and
                all(t is None or natural(t) and t.bit_length() <= self.width for t in self.tests),
                "Invalid gate")


def width(n, s, marked):
    return s+n.bit_length()+1 if marked else s+(n+1).bit_length()


def vehicle(n, x, i, marked):
    if marked:
        return 2*(n*x+i)+1
    return x*(n+1)+i+1


def desk(n, s, price, marked):
    r = 1 << s if price is None else price
    return 2*n*r+int(price is None) if marked else r*(n+1)


def place(vehicles, offices, here, key):
    return (IDLE,)+vehicles+(IDLE,)*here+(Bid(key),)+(IDLE,)*(offices-1-here)


@dataclass(frozen=True)
class Dispatch:
    score_bits: int
    scores: tuple
    prices: tuple
    gates: tuple
    enabled: tuple
    select: tuple
    policy: str

    def __post_init__(self):
        s = self.score_bits
        require(natural(s) and 0 < s < MAX_BITS, "Invalid score width")
        require(type(self.prices) is tuple and
                all(x is None or natural(x) and x <= 1 << s for x in self.prices), "Invalid price")
        n, m = len(self.scores), len(self.prices)
        require(type(self.scores) is tuple and all(type(row) is tuple and len(row) == m and
                all(natural(x) and x.bit_length() <= s for x in row)
                for row in self.scores), "Invalid scores")
        require(type(self.gates) is tuple and all(isinstance(g, Gate) and len(g.tests) == n
                for g in self.gates), "Wrong invitation size")
        require(type(self.enabled) is tuple and len(self.enabled) == n and
                all(type(x) is bool for x in self.enabled), "Invalid vehicle list")
        require(type(self.select) is tuple and len(self.select) == m and
                all(type(x) is bool for x in self.select) and
                word(self.policy, sum(self.select)+1), "Invalid policy")

    def program(self):
        n, s = len(self.scores), self.score_bits
        offices = len(self.gates)+len(self.prices)
        rows = []
        for g in self.gates:
            cars = tuple(IDLE if t is None else Need(t) for t in g.tests)
            rows.append(Round(g.width+1, place(cars, offices, len(rows), g.signal << 1)))
        for j, (r, mark) in enumerate(zip(self.prices, self.select, strict=True)):
            cars = tuple(Bid(vehicle(n, x[j], i, mark)) for i, x in enumerate(self.scores))
            rows.append(Round(width(n, s, mark), place(cars, offices, len(rows),
                                                      desk(n, s, r, mark)), mark))
        return Program((True,)+self.enabled+(True,)*offices, tuple(rows), self.policy)

    def direct(self):
        """Reference in terms of the users' inputs, independent of the codebook."""
        p, m = len(self.gates), len(self.prices)
        tail = p+m+1
        free = {i for i, b in enumerate(self.enabled) if b}
        bills = [tail if b else 0 for b in self.enabled]
        owners = list(range(1, p+1))
        for j, g in enumerate(self.gates):
            for i in tuple(free):
                if g.tests[i] is not None and not g.tests[i] & g.signal:
                    free.remove(i)
                    bills[i] = j+1
        hired, filled = [], []
        for j, r in enumerate(self.prices):
            winner = None
            if r is not None and free:
                best = max(free, key=lambda i: (self.scores[i][j], i))
                if self.scores[best][j] >= r:
                    winner = best
                    free.remove(best)
                    bills[best] = p+j+1
            hired.append(winner)
            filled.append(r is None or winner is not None)
            owners.append(tail if winner is not None else p+j+1)
        count = sum(b and take for b, take in zip(filled, self.select, strict=True))
        return dict(hired=tuple(hired), filled=tuple(filled),
                    exit=(tail,)+tuple(bills)+tuple(owners), count=count,
                    decision=int(self.policy[count]))

    def compare(self, result):
        expected = self.direct()
        require((result.exit, result.count) == (expected["exit"], expected["count"]),
                "Disagreement with direct dispatch")
        for i, r in enumerate(self.gates):
            require(result.winners[i] == 2*r.signal, "Wrong publication")
        for j, mark in enumerate(self.select):
            if mark:
                flag = result.winners[len(self.gates)+j] & 1
                require(flag == expected["filled"][j], "Wrong occupancy bit")
        return expected

    def check(self, tape, trace, lag=0):
        p = self.program()
        result = p.check(tape, trace, lag)
        report = self.compare(result)
        require(trace.answer == report["decision"], "Wrong dispatch answer")
        return dict(report, winners=result.winners, bills=result.bills)
