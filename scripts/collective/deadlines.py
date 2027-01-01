"""Find the least shortage and (optionally) its last bottleneck in one marker.

Hours are indexed by 1..m on input. The common shift A is introduced
only when preparing transmitters and listeners. A too-late option is m+1.
All tune quantities, score offsets and marker addresses use raw clocks.
"""
from dataclasses import dataclass
from functools import cached_property

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .cadence import Meter


def match(dates, m):
    """Independent earliest-deadline allocation. Keep original option identities."""
    options = sorted((x, j) for j, x in enumerate(dates))
    assigned = []
    cursor = 0
    for i in range(1, m+1):
        if cursor < len(options) and options[cursor][0] <= i:
            assigned.append((i, options[cursor][1]))
            cursor += 1
    return tuple(assigned)


def shortage(dates, m):
    """Largest deficient prefix. Label zero denotes full feasibility."""
    deficit, last = max((i-sum(x <= i for x in dates), i) for i in range(m+1))
    require(deficit == m-len(match(dates, m)), "Greedy optimum and prefix bound differ")
    return deficit, last if deficit else 0


def common(teams):
    require(teams and teams[0], "Missing dates")
    return tuple(map(max, zip(*teams, strict=True)))


def margin(d, i, offset, pulse):
    return 4*d*(i+1) + 4*int(pulse) - min(255, 4*d-4) - offset


def capacity(d, i, offset, n):
    return 4*d*(MAX_BITS-2*n+i)+514-max(0, 4*d-259)-offset


@dataclass(frozen=True)
class Counter:
    meter: Meter
    extra: int

    def __post_init__(self):
        m = self.meter
        require(1 <= m.low <= 256 and 1 <= m.high <= 256 and 1 <= m.credits <= MAX_BITS
                and (not self.extra or 4 <= self.extra <= 514), "Counter out of range")


def tune(d, i, n, z, pulse=True):
    """Exact lane test. Return None if that epoch cannot be synthesized."""
    require(0 <= i < d <= 128 and n >= 1, "Invalid clock")
    period = 4*d
    upper = min(255, period-4)
    if (2*n+1 > MAX_BITS or z < margin(d, i, 0, pulse) or
            z > capacity(d, i, 0, n)):
        return None
    h = min((z+upper-4*int(pulse))//period, MAX_BITS-2*n+i)
    if pulse:
        extra = min(514, z+upper-period*h)
    else:
        extra = 0
    low = period*h+extra-z
    if not pulse and not max(0, period-259) <= low <= upper:
        return None
    require(h > i and period*h+extra == z+low, "Entry phase or spare credit")
    return Counter(Meter(d, 2*n-i+h, low+1), extra)


@dataclass(frozen=True)
class Profile:
    jobs: int
    last: int
    gap: int = 4
    labeled: bool = True

    def __post_init__(self):
        require(1 <= self.jobs and 2*self.jobs+1 <= self.last <= 128 and
                self.gap in (2, 3, 4) and (self.labeled or self.gap == 4), "Unsupported profile")
        for i in range(1, self.jobs+1):
            require(self.offset(i)+self.gap <= 4*(self.base+i), "Zero spacing")
            for j in range(i+1, self.jobs+1):
                require(self.score(i, i) >= self.score(j, i-1)+self.gap, "Shortage spacing")
                if self.labeled:
                    require(self.score(j, 1) >= self.score(i, 1)+self.gap, "Label spacing")

    @property
    def base(self):
        return self.last-self.jobs

    @property
    def width(self):
        return 2*self.last+1

    @property
    def ranks(self):
        return range(self.jobs+1)

    def offset(self, i):
        if self.labeled:
            return (4-self.gap)*i
        return 4*max(0, i*i//4+1-self.base-i)

    def score(self, i, r):
        return max(0, 4*(self.base+i)*r-self.offset(i))

    def key(self, r, i):
        return r, i if r and self.labeled else 0

    @cached_property
    def codes(self):
        result = {}
        for i in self.ranks:
            for r in range(i+1):
                s = self.score(i, r)
                k = self.key(r, i)
                require(result.setdefault(s, k) == k, "Conflicting score")
        return result

    def locate(self, dates):
        """Predicted marker advances from the common epoch, using signed arithmetic."""
        times = tuple(4*(self.base+i)*(i-sum(t <= i for t in dates))-self.offset(i)
                      for i in self.ranks)
        key = self.key(*shortage(dates, self.jobs))
        require(self.codes[max(times)] == key, "Unexpected first marker")
        return times, key

    def send(self, dates):
        require(dates and len(dates)*self.width <= MAX_BITS and
                all(type(x) is int and 1 <= x <= self.jobs+1 for x in dates), "Invalid offers")
        return "".join("1"*(self.base+x) + "0"*(self.width-self.base-x) for x in dates)

    def bound(self, pulse):
        return max(margin(self.base+i, i, self.offset(i), pulse) for i in self.ranks)

    def prepare(self, n, *, pulse=True, scan=2048):
        require(n >= 1 and scan >= 0, "Missing options or negative reserve")
        first = self.bound(pulse)
        for q in range(first, first+1+(0 if pulse else scan)):
            rows = []
            for i in self.ranks:
                counter = tune(self.base+i, i, n, q+self.offset(i), pulse)
                if counter is None:
                    break
                rows.append(counter)
            else:
                return q, tuple(rows)
        return None


def frontier():
    return (Profile(15, 57), Profile(16, 63, 3), Profile(22, 62, labeled=False),
            Profile(31, 121, labeled=False), Profile(22, 122), Profile(23, 127, 2))


def correlation(m, change):
    require(m >= 4, "Need four offers")
    row = (1, 3, 3, 4, *range(5, m+1))
    other = (1, 3, 4, 3, *range(5, m+1)) if change else row
    return row, other
