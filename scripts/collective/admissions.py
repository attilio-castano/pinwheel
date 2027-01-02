"""Stream a lower triangle of conflicts. Request bit i belongs to job i."""
from dataclasses import dataclass

from streaming_wire_cases import require

from .flow import Ballot, Vote, schedule
from .inhibition import live, resolve
from .inhibition_raw import simulate


def pairs(n):
    return n*(n-1)//2


@dataclass(frozen=True)
class Jobs:
    rows: tuple
    requests: int

    @property
    def n(self):
        return len(self.rows)

    def __post_init__(self):
        require(self.rows and type(self.rows) is tuple and
                all(type(e) is int and 0 <= e < 1 << i for i, e in enumerate(self.rows)) and
                type(self.requests) is int and 0 <= self.requests < 1 << self.n,
                "Expected triangular rows and one valid request bit per job")

    def schedule(self):
        """Reference on the graph, independent of the clocks."""
        admitted = 0
        blockers = []
        for i, neighbors in enumerate(self.rows):
            bad = admitted & neighbors
            blockers.append((bad & -bad).bit_length()-1 if bad else self.n)
            if not bad and self.requests >> i & 1:
                admitted |= 1 << i
        return admitted, tuple(blockers)

    def flow(self, neutral=False):
        # Each destination knows only its own private row. Requests stay at the veto port.
        def ballot(j):
            listeners = sum((e >> j & 1) << i for i, e in enumerate(self.rows))
            return Ballot(Vote(1 << j, listeners), bool(self.requests >> j & 1))

        return schedule(self.n+int(neutral), map(ballot, range(self.n)))

    def compile(self, neutral=False):
        return self.flow(neutral).overlap()

    def verify(self, neutral=False):
        program = self.flow(neutral)
        t = program.overlap()
        grant, first = self.schedule()
        slots, = resolve(t)
        require(all(live(s.phase) & 1 for s in slots), "First vertex failed to maintain renewal")
        require(grant == sum(s.early << i for i, s in enumerate(slots)), "Wrong decisions")
        trial, = simulate(t)
        program.check_overlap(t, trial)
        require(grant.bit_count() % 2 == trial.exported, "Wrong admission parity")
        expected = first+(self.n,)*int(neutral)
        for (a, b), j in zip(trial.dates, expected, strict=True):
            require(b == t.clear+12*j+4, "Wrong first blocker")
            require(a == t.period+4*(self.n-min(self.n, j+1))+4, "Wrong relay stamp")
        return t, trial


def path(n, cut=False):
    """Toggle one edge to change the entire tail of a path, starting at job 1."""
    require(n >= 2, "Expected an edge")
    return Jobs((0, int(not cut))+tuple(1 << i for i in range(1, n-1)), (1 << n)-1)
