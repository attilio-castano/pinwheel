"""Program a degree-one ordered map with one timed hold per output class.

Inputs and targets are integer lifts. A hold at position x in [first,last)
denies the checkpoint at residue x%k on those dates. In booking calendars
only even residues are available. Unused permissions are left open.
"""
from dataclasses import dataclass

from streaming_wire_cases import require


def value(row, i):
    turns, j = divmod(i, len(row))
    return row[j]+turns*len(row)


def check(row):
    k = len(row)
    require(k >= 2 and all(type(x) is int for x in row) and
            all(x <= value(row, i+1) for i, x in enumerate(row)), "Invalid lift")


def representatives(row):
    """Rightmost input of each output class, allowing for the seam."""
    return tuple(i for i, x in enumerate(row) if x < value(row, i+1))


def price(row, n):
    """Minimum total vetoes if realizable at this length."""
    return sum(n+i-row[i] for i in representatives(row))


def apply(row, held):
    return tuple(x+int(x % len(row) not in held) for x in row)


def replay(k, word):
    row = tuple(range(k))
    for held in word:
        row = apply(row, held)
    return row


def prune(k, word):
    """Preserve every trajectory at the right boundary of a class.

    Bits are represented as sets of held positions. Keep the original
    word to replay it after identifying the right boundaries.
    """
    word = tuple(word)
    target = replay(k, word)
    active = representatives(target)
    row = tuple(range(k))
    for held in word:
        used = frozenset(row[i] % k for i in active if row[i] % k in held)
        row = apply(row, used)
        yield used
    require(row == target, "Veto elimination changed the map")


@dataclass(frozen=True)
class Hold:
    position: int
    first: int
    last: int


@dataclass(frozen=True)
class Program:
    k: int
    dates: int
    start: int
    output: int
    holds: tuple[Hold, ...]

    def word(self):
        """Expand the sparse description into sets of vetoes, one per date."""
        events = sorted((when, h.position % self.k, on)
                        for h in self.holds for when, on in ((h.first, True), (h.last, False)))
        # Process expirations before new holds on the same date and position.
        i, held = 0, set()
        for t in range(self.dates):
            while i < len(events) and events[i][0] == t:
                _, j, on = events[i]
                require((j in held) != on, "Overlapping holds at one phase")
                if on:
                    held.add(j)
                else:
                    held.remove(j)
                i += 1
            yield frozenset(held)

    def read(self, row, j):
        require(len(row) == self.k, "Wrong output width")
        return value(row, j-self.start)-self.output

    def decode(self, row):
        return tuple(self.read(row, j) for j in range(self.k))


@dataclass(frozen=True)
class Wheel:
    k: int
    waits: tuple[int, ...]

    def __post_init__(self):
        require(type(self.k) is int and self.k >= 2 and self.waits and
                all(type(i) is int and 0 <= i < self.k for i in self.waits) and
                self.waits == tuple(sorted(set(self.waits))), "Invalid wait positions")

    def stop(self, i):
        turn, j = divmod(i, len(self.waits))
        return turn*self.k+self.waits[j]

    def durations(self):
        """Least universal lengths with start only and with both offsets."""
        first, both = 0, 0
        for q in range(self.k-1):
            shortest = min(self.stop(i+q)-x for i, x in enumerate(self.waits))
            longest = max(self.stop(i+q+1)-x for i, x in enumerate(self.waits))
            first = max(first, self.k+longest-2*(q+1))
            both = max(both, self.k-1+shortest-2*q)
        return first, both

    def build(self, target, n, both=False):
        """Select the two offsets and at most k−1 intervals in O(k) work.

        At or above the universal duration this works for every target.
        Below it the sufficient interval condition can reject feasible maps.
        """
        k = self.k
        check(target)
        require(len(target) == k and type(n) is int and n >= 0, "Wrong dimensions")
        b = max(range(k), key=lambda i: target[i]-i)
        d = target[b]-b
        # Keep the last input in each group between b and b+k.
        ends = [j for j in range(b+1, b+k) if j == b+k-1 or
                value(target, j) < value(target, j+1)]
        q = len(ends)-1
        if both:
            pos = min(range(len(self.waits)), key=lambda i: self.stop(i+q)-self.stop(i))
            s = b+k-1-q-self.stop(pos)
        else:
            s = n-d
            turn, residue = divmod(b-s+k-1-q, k)
            pos = turn*len(self.waits)+sum(x < residue for x in self.waits)
        e = n-d-s
        require(self.stop(pos+q) <= b-s+n+q, "No common interval of waits")
        holds = []
        for index, j in enumerate(ends):
            x = self.stop(pos+index)
            first, last = x-(j-s), x+n-(value(target, j)+e)
            require(0 <= first <= last <= n, "Invalid interval")
            if first < last:
                holds.append(Hold(x, first, last))
        return Program(k, n, s, e, tuple(holds))


def days(k, word):
    """Convert a word confined to even positions to booking date strings."""
    require(k >= 3 and k % 2 == 1, "Wrong booking width")
    for held in word:
        require(all(0 <= i < k and i % 2 == 0 for i in held), "Unavailable checkpoint")
        yield "".join("0" if i in held else "1" for i in range(0, k, 2))


def vetoes(days):
    for day in days:
        yield frozenset(2*i for i, bit in enumerate(day) if bit == "0")
