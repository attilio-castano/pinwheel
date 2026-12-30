"""Compose scheduling blocks and synthesize shortest calendars.

A panel of k outputs determines an integer map by F(i+k)=F(i)+k.
The lengths computation is quadratic in k, independent of the number
of turns. The compiler takes O(k) per emitted date and linear scratch
space. It targets the repeated guard of collective.booking.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .booking import advance, shape


@dataclass(frozen=True)
class Summary:
    values: tuple[int, ...]

    def __post_init__(self):
        v = self.values
        require(type(v) is tuple and self.k >= 3 and self.k % 2 == 1 and
                all(type(y) is int for y in v) and tuple(sorted(v)) == v and
                v[-1] <= v[0]+self.k, "Expected a nondecreasing lift of odd period")

    @property
    def k(self):
        return len(self.values)

    @property
    def m(self):
        return (self.k+1)//2

    def __call__(self, x):
        turns, index = divmod(x, self.k)
        return turns*self.k+self.values[index]

    def shift(self, turns):
        return Summary(tuple(x+self.k*turns for x in self.values))

    def normal(self):
        return self.shift(-(self.values[0]//self.k))

    def then(self, after):
        """No rounding of the intermediate progress to a phase."""
        require(self.k == after.k, "Incompatible block widths")
        return Summary(tuple(map(after, self.values)))

    @property
    def cuts(self):
        return tuple(int(x < self(j+1)) for j, x in enumerate(self.values))

    @property
    def rank(self):
        return sum(self.cuts)

    @property
    def distance(self):
        return max(x-j for j, x in enumerate(self.values))

    def waiting(self, x):
        """Cumulative count before x, extended to negative positions."""
        turns, phase = divmod(x, self.k)
        return turns*self.m+(phase+1)//2

    def lengths(self):
        """Inclusive interval, None denotes no upper end. May be empty.

        For every h <= j let C count cuts from h to j. If there
        are at most C waiting positions in [h,F(j)], the length
        cannot exceed F(j)-h-C. Check one h per residue and jump
        back whole periods to the first applicable obstruction.
        """
        edges = self.cuts
        rank = sum(edges)
        excess = rank-self.m
        longest = None
        for j, end in enumerate(self.values):
            cuts = 0
            for h in range(j, j-self.k, -1):
                spare = self.waiting(end+1)-self.waiting(h)-cuts
                if spare <= 0 or excess > 0:
                    laps = 0 if spare <= 0 else (spare+excess-1)//excess
                    limit = end-h-cuts+laps*(self.k-rank)
                    longest = limit if longest is None else min(longest, limit)
                cuts += edges[(h-1) % self.k]
        return self.distance, longest

    def allows(self, dates):
        first, last = self.lengths()
        return type(dates) is int and dates >= max(0, first) and (last is None or dates <= last)

    def shortest(self):
        """Shortest representative up to adding or subtracting whole turns."""
        f = self.normal()
        return f if f.allows(f.distance) else f.shift(1)

    def padded(self, dates):
        """Use the highest possible representative at a given length."""
        require(type(dates) is int and dates >= 0, "Invalid length")
        f = self.shift((dates-self.distance)//self.k)
        require(f.allows(dates), "No representative has this length")
        return f

    def compile(self, dates=None):
        """Produce an exact lift. The identity uses an empty calendar."""
        dates = self.distance if dates is None else dates
        require(self.allows(dates), "Impossible calendar length for this exact target")
        edges = self.cuts
        floor = current = tuple(range(self.k))
        for i in range(1, dates+1):
            floor = push(edges, floor)
            next_row = tuple(max(u, v-dates+i) for u, v in zip(floor, self.values, strict=True))
            # A single answer per occupied checkpoint. Unused slots can all close.
            bits = ["0"]*self.m
            for x, y in zip(current, next_row, strict=True):
                j = x % self.k
                if j % 2 == 0 and x < y:
                    bits[j//2] = "1"
            day = "".join(bits)
            require(tuple(advance(x, day)[0] for x in current) == next_row,
                    "Inconsistent choices at a merge")
            yield day
            current = next_row
        require(current == self.values, "Compiler missed its target")


def push(cuts, row):
    """Forced moves and forward separation, including the last-to-first edge."""
    k = len(cuts)
    after = [x+x%k%2 for x in row]
    for j in range(1, 2*k):
        left, i = (j-1) % k, j % k
        bound = after[left]+cuts[left]-(k if i == 0 else 0)
        after[i] = max(after[i], bound)
    return tuple(after)


def identity(m):
    require(type(m) is int and m >= 2, "Need the checkpoint width")
    return Summary(tuple(range(2*m-1)))


def summarize(days, m=None):
    if days:
        _, width = shape(days)
        require(m is None or m == width, "Incompatible block width")
        m = width
    row = identity(m).values
    for day in days:
        row = tuple(advance(x, day)[0] for x in row)
    return Summary(row)
