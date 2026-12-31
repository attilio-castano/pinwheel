"""Repeated arbitration. Coordinates in this file start with the first strobe.

The winner is defined on integers. A separate small transducer computes
the two pulse dates on each word and the private charge on every device.
"""
from dataclasses import dataclass

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

PERIOD = 12


def lower_bits(teams, columns, levels):
    """Strongest partial-word lower bound. Use all partial counts from one to q-1."""
    require(teams >= 2 and columns > 0 and levels > 0, "Invalid dimensions")
    result = 0
    paths = 1
    for p in range(1, teams):
        paths = paths*(levels+p-1)//p
        targets = paths**columns
        # Exact integral ceiling of log_(p+1). No floating point near a boundary.
        lo, hi = 0, targets.bit_length()
        while lo < hi:
            mid = (lo+hi)//2
            if (p+1)**mid >= targets:
                hi = mid
            else:
                lo = mid+1
        result = max(result, lo)
    return result


@dataclass(frozen=True)
class Contest:
    width: int
    rows: tuple
    flags: tuple = ()

    def __post_init__(self):
        require(type(self.width) is int and self.width > 0 and self.rows and self.rows[0],
                "Expected at least one offer")
        require(self.offers <= MAX_BITS and all(len(row) == self.count and
                all(type(x) is int and x >= 0 and x.bit_length() <= self.width for x in row)
                for row in self.rows), "Invalid or oversized offers")
        if self.flags:
            require(len(self.flags) == self.teams and all(len(row) == self.count and
                    set(row) <= {"0", "1"} for row in self.flags), "Invalid flags")

    @property
    def teams(self):
        return len(self.rows)

    @property
    def count(self):
        return len(self.rows[0])

    @property
    def active(self):
        return self.count*(self.width+bool(self.flags))

    @property
    def slots(self):
        return self.active+self.count

    @property
    def offers(self):
        return 3*self.slots + self.active + 4

    @property
    def period(self):
        return PERIOD*self.slots

    @property
    def clear(self):
        return 4*self.offers-2

    @property
    def close(self):
        return self.clear+PERIOD*self.active+8

    def bits(self, team):
        return tuple(format(x, f"0{self.width}b")+(self.flags[team][j] if self.flags else "")
                     for j, x in enumerate(self.rows[team]))

    def private(self, team):
        cells = "".join(b+b+"1" for word in self.bits(team) for b in word+"1")
        return cells + "1"*(self.active+4)

    @property
    def strobe(self):
        return ("1"*(self.width+bool(self.flags))+"0")*self.count

    @property
    def select(self):
        # At slot start+4 only, the last data bit, or the optional flag.
        return ("000"*(self.width+bool(self.flags)-1)+"100000")*self.count

    @property
    def maxima(self):
        return tuple(map(max, zip(*self.rows, strict=True)))

    @property
    def leaders(self):
        return tuple(tuple(i for i, row in enumerate(self.rows) if row[j] == x)
                     for j, x in enumerate(self.maxima))

    @property
    def replies(self):
        if not self.flags:
            return tuple(x % 2 for x in self.maxima)
        return tuple(int(any(self.flags[i][j] == "1" for i in leaders))
                     for j, leaders in enumerate(self.leaders))

    @property
    def opposed(self):
        require(self.flags, "No post-auction vote")
        return tuple(int(any(self.flags[i][j] == "0" for i in leaders))
                     for j, leaders in enumerate(self.leaders))

    def private_scores(self, team):
        """First differences in the priority word, including any tie-breaking flag."""
        maxima = self.maxima
        if self.flags:
            maxima = tuple(2*x+b for x, b in zip(maxima, self.replies, strict=True))
        tails = tuple((int(bits, 2) ^ x).bit_length()
                      for bits, x in zip(self.bits(team), maxima, strict=True))
        return sum(tails), sum(v > 0 for v in tails)

    def read_clocks(self, relay, detector):
        """Use completion times only, relative to the first strobe tick."""
        good, rest1 = divmod(relay-self.period-4, 4)
        prefix, rest2 = divmod(detector-self.clear-4, PERIOD)
        require(rest1 == rest2 == 0, "Off-grid participant fetch")
        return self.active-prefix, self.active-prefix-good


@dataclass(frozen=True)
class Slot:
    early: bool
    late: bool
    phase: tuple
    votes: tuple

    def wave(self):
        return bytes(4)+bytes((self.early, self.early or self.late, self.late))+bytes(5)


def step(inputs, memory):
    """A slot begins live (0), or with self-inhibition covering phase 4 or 5."""
    votes = tuple(0 if phase else 1 if bit == "1" else 2
                  for bit, phase in zip(inputs, memory, strict=True))
    early, late = 1 in votes, 2 in votes
    require(early or late, "No surviving prefix")
    phase = tuple(max(state, 4 if early else 5) if state else 4 if v == 2 and early else 0
                  for state, v in zip(memory, votes, strict=True))
    return Slot(early, late, phase, votes)


def play(c):
    """Finite-state reference, advancing by one whole bit at a time."""
    blank = (0,)*c.teams
    slots = []
    for words in zip(*(c.bits(i) for i in range(c.teams)), strict=True):
        before = blank
        for bits in zip(*words, strict=True):
            s = step(bits, before)
            slots.append(s)
            before = s.phase
        slots.append(Slot(False, False, blank, blank))
    return tuple(slots)


def stop_dates(c, slots):
    dates = []
    for i in range(c.teams):
        relay = sum(s.votes[i] != 0 for s in slots)
        detector = sum(s.phase[i] != 0 for s in slots)
        u = c.period+4*(c.active-relay)+4
        v = c.clear+PERIOD*(c.active-detector)+4
        require(c.read_clocks(u, v) == c.private_scores(i), "Wrong private clock report")
        dates.append((u, v))
    return tuple(dates)
