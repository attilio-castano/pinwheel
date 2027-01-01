"""Table synthesis for a phase register selected by OR of private decisions.

The common word opens all tests except SHUT and forces just FORCE. A yes
adds vetoes, either a gate closure on B or a force on Y, at the edits.
Position zero is scratch. A label and an output are both 1-based.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

KEEP, SHUT, FORCE = range(3)


def rotation(n, by):
    return tuple(1+(i+by) % n for i in range(n))


def move(i, j):
    require(i != j, "Fixed point")
    if i < j:
        return [(i, KEEP, SHUT), (j, FORCE, FORCE)]
    return [(i, SHUT, SHUT), (j, KEEP, FORCE), (i, FORCE, FORCE)]


def visits(table):
    """Strip leaves. Solve the permutation first, then extend to the peeled forest."""
    rest = set(range(1, len(table)+1))
    require(rest and all(type(y) is int and y in rest for y in table), "Invalid table")
    f = dict(enumerate(table, 1))
    leaves = []
    while free := rest - {f[k] for k in rest}:
        leaves.extend(sorted(free))
        rest -= free
    prev = {f[k]: k for k in rest}
    while rest:
        x = max(rest)
        rest.remove(x)
        if x == f[x]:
            continue
        yield x, SHUT, SHUT
        yield 0, FORCE, FORCE
        hole = x
        while prev[hole] != x:
            src = prev[hole]
            rest.remove(src)
            yield from move(src, hole)
            hole = src
        yield 0, SHUT, SHUT
        yield hole, KEEP, FORCE
        yield x, FORCE, FORCE
    for i in reversed(leaves):
        yield from move(i, f[i])


def frames(k, actions):
    """Omit idle tests between successive increasing visits."""
    row = [(KEEP, KEEP)]*k
    pos = -1
    for j, off, on in actions:
        if j <= pos:
            yield tuple(row)
            row = [(KEEP, KEEP)]*k
        row[j] = off, on
        pos = j
    if pos >= 0:
        yield tuple(row)


def step(state, row):
    """Test the old phase, then look for a forced position if needed."""
    if state is not None and row[state] != SHUT:
        return state
    start = 0 if state is None else state+1
    return next((j for j in range(start, len(row)) if row[j] == FORCE), None)


def play(state, rows):
    misses = 0
    for row in rows:
        state = step(state, row)
        misses += state is None
    return state, misses


@dataclass(frozen=True)
class Switch:
    table: tuple
    word: tuple

    @classmethod
    def make(cls, table):
        word = tuple(frames(len(table)+1, visits(table)))
        trial = cls(tuple(table), word)
        edits = [(u, v) for r in word for u, v in r if u != v]
        require(len(edits) == trial.support and len(word) <= 2*len(edits)
                and all(u == KEEP and v in (SHUT, FORCE) for u, v in edits), "Move budget")
        return trial

    @property
    def support(self):
        return sum(i != y for i, y in enumerate(self.table, 1))

    def branch(self, yes):
        return tuple(tuple(p[int(yes)] for p in row) for row in self.word)

    def check(self):
        for yes in (False, True):
            rows = self.branch(yes)
            for i, y in enumerate(self.table, 1):
                require(play(i, rows) == (y if yes else i, int(y < i)),
                        f"Miscompiled {self.table} on {i}, choice {yes}")


def init(n, i):
    require(1 <= i <= n, "Invalid address")
    return tuple(FORCE if j == i else KEEP for j in range(n+1))


@dataclass(frozen=True)
class Tape:
    """One team per switch. Each private bit is repeated at that switch's edits only."""
    start: int
    steps: tuple       # Switch, tuple of private votes

    def __post_init__(self):
        require(self.steps and all(len(s.table) == self.n and votes and
                all(type(v) is bool for v in votes) for s, votes in self.steps), "Bad team")
        require(1 <= self.start <= self.n, "Missing address")

    @property
    def n(self):
        return len(self.steps[0][0].table)

    @property
    def depth(self):
        return sum(len(s.word) for s, _ in self.steps)

    @property
    def rows(self):
        return (init(self.n, self.start),)+tuple(
            r for s, votes in self.steps for r in s.branch(any(votes)))

    def path(self):
        x, loss = self.start, 0
        yield x, loss
        for s, votes in self.steps:
            y = s.table[x-1]
            loss += int(y < x)
            if any(votes):
                x = y
            yield x, loss

    @property
    def answer(self):
        return tuple(self.path())[-1]

    def offers(self):
        """Each tuple is (owner, line, position offset, bits). Zero sinks the line."""
        common = [u for s, _ in self.steps for r in s.word for u, _ in r]
        k = self.n+1
        yield "gate", "B", 0, "1"*k+bits(common, SHUT)
        yield "fill", "Y", 0, bits(init(self.n, self.start), FORCE)
        if common:
            yield "force", "Y", k, bits(common, FORCE)
        pos = k
        for i, (s, votes) in enumerate(self.steps):
            edits = [v if u != v else KEEP for r in s.word for u, v in r]
            for kind, wire in ((SHUT, "B"), (FORCE, "Y")):
                if kind in edits:
                    for j, yes in enumerate(votes):
                        word = bits(edits, kind) if yes else "1"*len(edits)
                        yield f"vote-{i}-{j}", wire, pos, word
            pos += len(edits)


def bits(actions, target):
    return "".join("0" if x == target else "1" for x in actions)


def resolved(tape):
    """Passive contact resolution, before the observer adds its own feedback."""
    length = (tape.n+1)*(tape.depth+1)
    B, Y = bytearray(length), bytearray(length)
    for _, line, offset, word in tape.offers():
        trace = B if line == "B" else Y
        for j, bit in enumerate(word, offset):
            trace[j] |= bit == "0"
    require(not any(b & y for b, y in zip(B, Y, strict=True)), "Unnecessary force")
    return tuple(SHUT if b else FORCE if y else KEEP for b, y in zip(B, Y, strict=True))
