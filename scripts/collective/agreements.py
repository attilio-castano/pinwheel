"""Ordered mutual commitments with private, individually readable receipts.

Edge j is accepted if each endpoint is still free and both offer when
that edge is proposed. A port willing on only one side stays in the pool.
"""

from dataclasses import dataclass

from streaming_wire_cases import require

from .arbitration import PERIOD
from .duplex import duel, initialize, parity


@dataclass(frozen=True)
class Edge:
    i: int
    j: int
    left: bool = True
    right: bool = True

    def op(self):
        return duel(int(self.left) << self.i, int(self.right) << self.j)


@dataclass(frozen=True)
class Offers:
    teams: int
    edges: tuple
    start: int

    def __post_init__(self):
        require(type(self.teams) is int and self.teams > 0 and
                type(self.start) is int and 0 <= self.start < 1 << self.teams,
                "Start mask")
        require(type(self.edges) is tuple and all(isinstance(e, Edge) and e.i != e.j and
                all(type(x) is int and 0 <= x < self.teams for x in (e.i, e.j)) and
                type(e.left) is type(e.right) is bool for e in self.edges), "Bad endpoint")

    def tape(self):
        init = initialize(self.teams, self.start)
        return parity(self.teams, (init,)+tuple(e.op() for e in self.edges))

    def greedy(self):
        """Reference matching. Time zero is initialization, last is the unpaired sentinel."""
        receipt = [None if self.start >> i & 1 else 0 for i in range(self.teams)]
        matches = []
        for t, e in enumerate(self.edges, 1):
            if e.left and e.right and receipt[e.i] is None and receipt[e.j] is None:
                receipt[e.i] = receipt[e.j] = t
                matches.append(t)
        n = len(self.edges)+1
        return tuple(matches), tuple(n if r is None else r for r in receipt)

    def check(self, tape, trace):
        count = trace.check(tape)
        matches, receipt = self.greedy()
        decoded = []
        for i, (_, stop) in enumerate(trace.dates):
            j, rem = divmod(stop-tape.clear-4, PERIOD)
            require(rem == 0 and 0 <= j <= tape.active, "Non-integral detector date")
            if j not in (0, tape.active):
                edge = self.edges[j-1]
                require(i in (edge.i, edge.j) and j in matches, "False receipt")
            decoded.append(j)
        require(tuple(decoded) == receipt and count == len(matches), "Incorrect commitments")
        return matches, receipt


def path(n, include):
    edges = tuple(Edge(i, i+1) for i in range(n-1))
    return Offers(n, edges, (1 << n)-2+int(include))
