"""Edit a conflict by redistributing time between two pulse rows.

    change = DEFAULT.edit("B", 2, needs(0))
    net = quiet.install(a, b, mask, book, program=change)

avoid(i) reads i's grant. needs(i) reads i's original request, even if
i was turned down. None removes the dependency. Indices start at zero.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .admissions import Jobs
from .checks import natural


@dataclass(frozen=True)
class Test:
    job: int
    missing: bool

    def __post_init__(self):
        require(natural(self.job) and self.job < 5 and type(self.missing) is bool,
                "Only jobs 0 to 4 can have later listeners")


def avoid(i):
    return Test(i, False)


def needs(i):
    return Test(i, True)


# (Job, slot of its pulse on the private wire). B publishes each grant
# except the last. A copies 2 one slot later and also publishes 4.
A = ((2, 4), (4, 5))
B = tuple((j, j+1) for j in range(5))


def readable(bus, j):
    return {i: slot for i, slot in bus if slot <= j}


def advance(bus, j, test):
    """Move the guard this many clocks earlier and refund them after it."""
    taps = readable(bus, j)
    if test is None:
        return 18 if taps else 0
    require(isinstance(test, Test) and test.job in taps, "No such earlier pulse on this wire")
    return 36*(j-taps[test.job]) + 9*int(test.missing)


def jobs(rules, requests):
    """Specification only. This prefilter is never used by the installer."""
    require(natural(requests) and requests < 64, "Expected six request bits")
    enabled = requests
    edges = []
    for j, test in enumerate(rules):
        edges.append(1 << test.job if test and not test.missing else 0)
        if test and test.missing and not requests >> test.job & 1:
            enabled &= ~(1 << j)
    return Jobs(tuple(edges), enabled)


@dataclass(frozen=True)
class Program:
    a: tuple
    b: tuple

    def __post_init__(self):
        for bus, rules in ((A, self.a), (B, self.b)):
            require(type(rules) is tuple and len(rules) == 6, "Need six local choices")
            for j, test in enumerate(rules):
                advance(bus, j, test)

    def edit(self, bank, job, test):
        require(bank in ("A", "B") and natural(job) and job < 6, "Unknown bank or job")
        rules = list(self.a if bank == "A" else self.b)
        rules[job] = test
        return Program(tuple(rules), self.b) if bank == "A" else Program(self.a, tuple(rules))

    def timing(self, port):
        bus, rules = (A, self.a) if port < 6 else (B, self.b)
        return advance(bus, port%6, rules[port%6])

    def grants(self, a, b):
        return jobs(self.a, a).schedule()[0], jobs(self.b, b).schedule()[0]

    def reference(self, a, b, mask, book):
        grants = self.grants(a, b)
        job = next(j for j in range(7) if not (grants[0] | grants[1]) >> j & 1)
        crew = next((i for i in range(3) if book.eligible[job] >> i & 1), 3)
        return grants, (job, crew), mask >> crew & 1

    def effective(self, wires):
        """Interpret late blocker taps. No guarantee for any other late net."""
        require(bounded(wires), "Tap outside the edit rule")

        def keep(base, rules):
            def rule(j, test):
                if test is None:
                    return None
                delay, = (t.delay for t in wires[base+j][0] if t.chip == base+test.job)
                return test if delay <= 2 else None
            return tuple(rule(j, test) for j, test in enumerate(rules))

        return Program(keep(0, self.a), keep(6, self.b))


def bounded(wires):
    return all(t.delay <= (4 if port < 12 else 2)
               for port, pair in enumerate(wires) for line in pair for t in line)


DEFAULT = Program((None, None, None, None, avoid(2), avoid(4)),
                  (None, avoid(0), avoid(1), avoid(2), avoid(3), avoid(4)))
