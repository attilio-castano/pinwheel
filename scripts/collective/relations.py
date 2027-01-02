"""Unions of live paths. Labels may change at every step.

One wire per state. A transition consumes two inputs, tail and gated
strobe. All transitions ending at that state share a low-dominant line.
"""
from dataclasses import dataclass
from itertools import chain

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .programs import binary, bits


@dataclass(frozen=True)
class Board:
    size: int
    links: tuple  # (tail state, head state, control label) on each guard
    seed: frozenset
    controls: tuple  # one group of words per label, meet within a group
    observe: tuple  # one state per TX return or None for the union

    def __post_init__(self):
        def index(i, n):
            return type(i) is int and 0 <= i < n

        require(type(self.size) is int and self.size > 0 and self.links, "Empty board")
        require(self.controls and all(self.controls), "Missing strobe")
        require(all(index(u, self.size) and index(v, self.size) and index(c, len(self.controls))
                    for u, v, c in self.links), "Invalid transition")
        require(all(index(v, self.size) for v in self.seed)
                and self.seed <= {v for _, v, _ in self.links}, "No driver to set initial state")
        require(self.n+1 <= MAX_BITS and all(len(bits(s)) == self.n
                for s in chain(*self.controls)), "Control lengths")
        require(len(self.observe) == sum(map(len, self.controls))
                and all(v is None or index(v, self.size) for v in self.observe), "Invalid tap")

    @property
    def n(self):
        return len(self.controls[0][0])

    def initial(self):
        """Use an incoming guard to drive each initially live state."""
        seen = set()
        hot = []
        for _, v, _ in self.links:
            hot.append(v in self.seed and v not in seen)
            seen.add(v)
        return tuple(hot)

    def words(self):
        """Suppress the last strobe at the leader, independent of owner lag."""
        return tuple(s+("0" if k == 0 else "1")
                     for group in self.controls for k, s in enumerate(group))

    def advance(self, active, t):
        high = [all(s[t] == "1" for s in group) for group in self.controls]
        return tuple(u in active and high[c] for u, _, c in self.links)

    def history(self):
        states, fired = [self.seed], []
        for t in range(self.n):
            row = self.advance(states[-1], t)
            fired.append(row)
            states.append(frozenset(v for (_, v, _), b in zip(self.links, row, strict=True) if b))
        return states, fired

    def replies(self, states):
        """Complement each RX data bit. Skip the first, which precedes the run."""
        return tuple(binary(bool(s) if v is None else v in s for s in states[1:])
                     for v in self.observe)


def path_counts(net):
    """Arithmetic counterpart. Equal final support can hide different multiplicities."""
    current = tuple(int(v in net.seed) for v in range(net.size))
    answers = [current]
    for j in range(net.n):
        total = [0]*net.size
        for u, v, c in net.links:
            if all(word[j] == "1" for word in net.controls[c]):
                total[v] += current[u]
        current = tuple(total)
        answers.append(current)
    return answers


def flip_path():
    """Two distinct ways to the same state. At the third step they are one."""
    return Board(4, ((0, 1, 0), (0, 2, 0), (1, 3, 0), (2, 3, 1), (3, 0, 2)),
                 frozenset({0}), (("110"*3,), ("010"*3, "010010000"), ("001"*3,)),
                 (None, 0, 1, 3))
