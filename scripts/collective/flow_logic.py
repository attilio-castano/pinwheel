"""Apply a different Boolean update to every bit after one collective vote.

Program bit i with a four-bit truth table, indexed by x[i] + 2*c.
The first two entries apply when the public condition c is false.
Bit zero is the first data port. See collective-language.md.
"""

from dataclasses import dataclass

from streaming_wire_cases import require

from .flow import A, B, BOTH, Program, Pulse, Slot, Vote, natural
from .flow_register import load, probe

# Unary maps indexed by x. Use when() to condition them on the vote.
CLEAR, FLIP, KEEP, SET = range(4)


@dataclass(frozen=True)
class Update:
    sources: int
    tables: tuple[int, ...]
    allow_short: bool = True  # disable to reproduce the fixed-length InPlace.program

    def __post_init__(self):
        require(type(self.allow_short) is bool, "Unknown code selection")
        require(type(self.tables) is tuple and self.tables and
                all(natural(f) and f < 16 for f in self.tables), "One binary table per site")
        require(natural(self.sources) and self.sources.bit_length() <= self.n, "Invalid voters")

    @property
    def n(self):
        return len(self.tables)

    @property
    def conditional(self):
        return all(f & 3 == KEEP for f in self.tables)

    @property
    def short(self):
        return self.allow_short and self.conditional

    def apply(self, x, *, paired=False):
        """Independent simultaneous assignment. A paired bank votes on zeros."""
        require(natural(x) and x.bit_length() <= self.n, "Invalid input")
        c = bool(self.sources & (~x if paired else x))
        return sum(((f >> ((x >> i & 1)+2*c)) & 1) << i for i, f in enumerate(self.tables))


def when(sources, functions):
    """Keep state on a miss. On a hit independently clear, flip, keep or set."""
    row = tuple(functions)
    require(all(natural(f) and f <= SET for f in row), "Invalid unary map")
    return Update(sources, tuple(KEEP+4*f for f in row))


# Each pair records public votes and markers, respectively.
# The sixth vote is an echo supplied by the two conditional speakers.
_BEFORE = ((0, A), (B, 0), (A, B), (0, BOTH), (A, 0))
_SHORT = ((B, 0), (A, 0))
_LONG = ((BOTH, 0), (B, 0), (A, B), (0, BOTH), (A, 0), (BOTH, 0))+_SHORT

# Private listening times in the first-contact search witnesses.
# Every site is ready on entry to slot six exactly for a stored zero.
_BRANCH = {2: "00001001", 6: "00001201", 10: "00100001", 14: "00100201", 15: "00001000"}
_BINARY = (
    "00001000000001", "00100200100001", "00001000001201", "00001120001201",
    "00100120100001", "00100000100001", "00001200001201", "00001020001201",
    "00001020100001", "00001200100001", "00100000001201", "00100120001201",
    "00001120100001", "00001000100001", "00100200001201", "00001000000000",
)


def _block(rule, paired, double):
    n = rule.n
    if paired:
        # Voters supply both halves of a NAND directly from two copies.
        speakers = rule.sources, rule.sources << n
        codes = rule.tables*2
    else:
        # Both scratch sites listen on the first vote. They now hold !c.
        # Code 15 restores them unconditionally.
        speakers = 1 << n, 1 << (n+1)
        codes = rule.tables+(15, 15)
        yield Slot(a=Vote(rule.sources, speakers[0] | speakers[1]))
    taps = _BRANCH if rule.short else _BINARY
    words = tuple(taps[f] for f in codes)
    suffix = _SHORT if rule.short else _LONG
    pilots = 1 << len(codes)
    for control, column in zip(_BEFORE+((None, A),)+suffix, zip(*words, strict=True), strict=True):
        votes, renew = control
        left = right = 0
        for i, letter in enumerate(column):
            if letter == "1":
                left |= 1 << i
            elif letter == "2":
                right |= 1 << i
        if votes is None:
            early, late = Vote(speakers[0], left), Vote(speakers[1], right)
        else:
            require((votes & A or not left) and (votes & B or not right), "Tap without pulse")
            early = Vote(pilots, left) if votes & A else None
            late = Vote(pilots << int(double), right) if votes & B else None
        yield Pulse(early, late,
                    expire=BOTH ^ renew)


@dataclass(frozen=True)
class Bank:
    """All blocks use a common layout. Mixed programs reserve both fixed speakers."""
    n: int
    paired: bool = False
    double: bool = True

    def __post_init__(self):
        require(natural(self.n) and self.n and type(self.paired) is type(self.double) is bool,
                "Invalid bank")

    @property
    def sites(self):
        return (2*self.n if self.paired else self.n+2)+1+int(self.double)

    def begin(self, x):
        require(natural(x) and x.bit_length() <= self.n, "Invalid initial word")
        if self.paired:
            return Program(self.sites, (load(2*self.n, self.sites, x | (x << self.n)),))
        return Program(self.sites, (load(self.n, self.sites, x),))

    def step(self, rule):
        require(isinstance(rule, Update) and rule.n == self.n, "Register width mismatch")
        require(rule.short or self.double, "General updates need two fixed speakers")
        return Program(self.sites, tuple(_block(rule, self.paired, self.double)))

    def read(self, i):
        return Program(self.sites, (probe(self.n, i),))

    def program(self, x, rules, i):
        """Load once. Repeat without a release or query to the host. Probe bit i."""
        def pulses():
            yield from self.begin(x).slots
            for r in rules:
                yield from self.step(r).slots
            yield from self.read(i).slots
        return Program(self.sites, tuple(pulses()))
