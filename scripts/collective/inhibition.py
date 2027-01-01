"""A sequence of simultaneous votes and selective inhibitions.

Integer bitsets name parties with bit zero the first port. A single bank
receives its own votes. With two banks they hear each other. Every tape
has one final automatic blank. Additional quiet strobes cost a full slot.
"""
from dataclasses import dataclass

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .arbitration import PERIOD, Slot


@dataclass(frozen=True)
class Mask:
    offer: int
    drop: int
    enable: bool = True
    strobe: bool = True

    def votes(self, live):
        if not self.strobe:
            return 0, 0
        early = live & self.offer if self.enable else 0
        return early, live ^ early


def letter(value):
    return "1" if value else "0"


@dataclass(frozen=True)
class Tape:
    teams: int
    commands: tuple
    reads: tuple

    def __post_init__(self):
        require(type(self.teams) is int and self.teams > 0 and self.commands and
                self.offers <= MAX_BITS, "Empty or oversized tape")
        require(isinstance(self.commands, tuple) and all(
            isinstance(op, Mask) and type(op.enable) is type(op.strobe) is bool and
            all(type(v) is int and v >= 0 and v.bit_length() <= self.teams
                for v in (op.offer, op.drop)) for op in self.commands), "Invalid mask")
        require(isinstance(self.reads, tuple) and self.reads == tuple(sorted(set(self.reads)))
                and all(type(x) is int and 0 <= x < self.active for x in self.reads),
                "Invalid read positions")

    @property
    def active(self):
        return len(self.commands)

    @property
    def slots(self):
        return self.active+1

    @property
    def offers(self):
        return 3*self.slots+self.active+4

    @property
    def period(self):
        return PERIOD*self.slots

    @property
    def clear(self):
        return 4*self.offers-2

    @property
    def close(self):
        return self.clear+PERIOD*self.active+8

    @property
    def count(self):
        return len(self.reads)

    def private(self, i):
        bit = 1 << i
        data = (letter(m.offer & bit)+letter(not m.drop & bit)+"1" for m in self.commands)
        return "".join(data)+"111"+"1"*(self.active+4)

    @property
    def strobe(self):
        return "".join(letter(m.strobe) for m in self.commands)+"0"

    @property
    def request(self):
        return "".join(letter(m.enable)+"11" for m in self.commands)+"111"

    @property
    def select(self):
        keep = set(self.reads)
        return "".join("100" if j in keep else "000" for j in range(self.slots))

    @property
    def replies(self):
        """Selected answers in single-bank mode."""
        slots = resolve(self)[0]
        return tuple(int(slots[j].early) for j in self.reads)


def live(phase):
    return sum(1 << j for j, v in enumerate(phase) if not v)


def receive(old, drop, yes, present):
    if not present:
        return (0,)*len(old)
    return tuple(max(v, 4 if yes else 5) if v else 4 if yes and drop >> i & 1 else 0
                 for i, v in enumerate(old))


def resolve(*tapes):
    """Finite three-state model with the outgoing and incoming buses kept distinct."""
    require(len(tapes) in (1, 2) and len({t.active for t in tapes}) == 1, "Mismatched tapes")
    phases = [(0,)*t.teams for t in tapes]
    outputs = [[] for _ in tapes]
    for ops in zip(*(t.commands for t in tapes), strict=True):
        voices = [op.votes(live(p)) for op, p in zip(ops, phases, strict=True)]
        for z, (op, row) in enumerate(zip(ops, outputs, strict=True)):
            early, late = voices[z]
            sent = tuple((early >> i & 1)+2*(late >> i & 1) for i in range(tapes[z].teams))
            heard, second = voices[-1-z]
            phases[z] = receive(phases[z], op.drop, bool(heard), bool(heard or second))
            row.append(Slot(bool(early), bool(late), phases[z], sent))
    for t, row in zip(tapes, outputs, strict=True):
        zero = (0,)*t.teams
        row.append(Slot(False, False, zero, zero))
    return tuple(tuple(row) for row in outputs)


def charges(row, i):
    return (sum(s.votes[i] != 0 for s in row), sum(s.phase[i] != 0 for s in row))
