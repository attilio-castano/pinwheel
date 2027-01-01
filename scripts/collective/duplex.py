"""Two offers, two disjoint renewal phases and a masked sum of products.

Bit i of a mask belongs to port i. For a pair, bit zero is the early (A)
side, bit one is the later (B) side. The address counts slots where every
selected side spoke, including the constant true test with no sides selected.
"""

from dataclasses import dataclass

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .arbitration import PERIOD
from .inhibition import letter, live


@dataclass(frozen=True)
class Action:
    a: int
    b: int
    d: int
    e: int
    keep: int = 3

    def __post_init__(self):
        require(all(type(x) is int and x >= 0 for x in (self.a, self.b, self.d, self.e, self.keep))
                and not self.a & self.b and self.keep < 4, "Invalid duplex masks")

    @property
    def ports(self):
        return self.a | self.b | self.d | self.e

    def votes(self, eligible):
        return self.a & eligible, self.b & eligible

    def transmit(self, i):
        pin = 1 << i
        return (letter(self.a & pin)+letter(self.b & pin)+
                letter(not self.d & pin)+letter(not self.e & pin)+"11")

    def next_phase(self, i, old, a, b):
        """The finite update checked by Duplex.detector_table."""
        if not old and a and self.d >> i & 1:
            return 4
        if old in (4, 5):
            if a or self.keep & 1:
                return old if a else 5
            if old == 5:
                return 6 if b else 0
        if old in (6, 7):
            return old if b else 7 if self.keep & 2 else 0
        return 6 if b and self.e >> i & 1 else 0


def duel(left, right):
    return Action(left, right, right, left)


def rest(keep):
    return Action(0, 0, 0, 0, keep)


def initialize(n, eligible):
    """Force one A, then load individual eligibility through the D contact."""
    group = (1 << n)-1
    require(n > 0 and type(eligible) is int and 0 <= eligible <= group, "Invalid eligibility")
    return Action(group, 0, group ^ eligible, 0)


@dataclass(frozen=True)
class Slot:
    left: int
    right: int
    keep: int
    phase: tuple

    @property
    def answer(self):
        return bool(self.left)+2*bool(self.right)

    @property
    def free(self):
        return live(self.phase)

    def wave(self):
        a, b = bool(self.left), bool(self.right)
        return bytes([0]*4+[a, a or self.keep & 1, b, b or bool(self.keep & 2)]+[0]*4)


@dataclass(frozen=True)
class Tape:
    teams: int
    actions: tuple
    select: tuple
    table: str

    def __post_init__(self):
        require(type(self.teams) is int and self.teams > 0 and
                type(self.actions) is tuple and
                all(isinstance(x, Action) and x.ports.bit_length() <= self.teams
                    for x in self.actions) and self.clear//2 <= MAX_BITS, "Invalid tape")
        require(type(self.select) is tuple and len(self.select) == self.active and
                all(type(x) is int and 0 <= x <= 3 for x in self.select), "Invalid selections")
        require(type(self.table) is str and len(self.table) == self.active+1 and
                set(self.table) <= set("01"), "Invalid policy")

    @property
    def active(self):
        return len(self.actions)

    @property
    def period(self):
        return PERIOD*(self.active+1)

    @property
    def clear(self):
        return self.period+4*self.active+14

    @property
    def close(self):
        return self.clear+PERIOD*self.active+10

    def private(self, i):
        return "".join(x.transmit(i) for x in self.actions+(rest(0),))+"1"*(2*self.active+7)

    @property
    def strobe(self):
        return "110000"*(self.active+1)

    @property
    def marker(self):
        """Shifted by one slow tick. HALT sinks B just before the Y drain."""
        return "".join("11"+letter(not x.keep & 1)+letter(not x.keep & 2)+"11"
                       for x in self.actions+(rest(0),))+"1"*(2*self.active+6)

    @property
    def measure(self):
        """Opens at 4,6. End the source two ticks after the relay strobe."""
        return "".join("00"+letter(x & 1)+letter(x & 2)+"00" for x in self.select)+"0"*7

    def run(self):
        phase = (0,)*self.teams
        for x in self.actions+(rest(0),):
            a, b = x.votes(live(phase))
            phase = tuple(x.next_phase(i, old, a, b) for i, old in enumerate(phase))
            yield Slot(a, b, x.keep, phase)

    def total(self, slots):
        return sum(s.answer & m == m for s, m in zip(slots[:-1], self.select, strict=True))


def parity(n, actions):
    word = tuple(actions)
    odd = "".join(str(i % 2) for i in range(len(word)+1))
    return Tape(n, word, (3,)*len(word), odd)
