"""Five-state words for a proposed change to the last low clock.

These are logical PASS bits. The first k-1 clocks of a frame always
pass, the last is programmable. Every raw clock reads a LOW to pass.
This module does not change or simulate the existing chip.
"""
from dataclasses import dataclass
from itertools import product

from streaming_wire_cases import require

ID = tuple(range(5))
REVERSE = ID[::-1]
SWAP = (0, 1, 3, 2, 4)
ALL = tuple(product(ID, repeat=5))


def raw(k, phase, word, retry=2):
    """Individual clocks, independent of the shortcuts in move and the compiler."""
    require(k >= 3 and 0 <= phase <= k and retry in (0, 1, 2), "Invalid clock profile")
    require(set(word) <= {"0", "1"}, "Expected a binary word")
    hits = 0
    for b in word:
        for tick in range(k):
            passing = tick != k-1 or b == "1"
            if phase == 0 and passing:
                hits += 1
                phase = k
            elif phase == 1 and not passing:
                phase = retry
            else:
                phase = max(0, phase-1)
    return phase, hits


def move(k, phase, passing):
    """One frame. The spare phase k can be held only across a frame boundary."""
    if phase == k:
        return (0 if passing else 2), 0
    if phase == k-1 and not passing:
        return 0, 0
    return phase+1, 1


def invert(word):
    return word.translate(str.maketrans("01", "10"))


@dataclass(frozen=True)
class Pair:
    low: str
    high: str

    def send(self, yes):
        """Physical TX levels. One veto forces the second program."""
        return invert(self.low if yes else self.high)

    def check(self, f, g, hits):
        k = len(f)
        require(len(g) == k and len(self.low) == len(self.high) and
                all(x <= y for x, y in zip(self.low, self.high)), "Incompatible words")
        for w, target in ((self.low, f), (self.high, g)):
            for i in range(k):
                require(raw(k, i, w) == (target[i], hits), "Incorrect phase or bill")


def effects(k, n):
    """Track q + (k+1) times the number of frames without a match."""
    for b in (False, True):
        step = [move(k, q, b) for q in range(k+1)]
        yield [y + (k+1)*(m+1-h) for m in range(n+1) for y, h in step]


def layers(width, balanced):
    """Positive search. Only the relaxed case is used for a lower bound.

    For the balanced construction keep the unwrapped position in the
    original interval even inside a word. This prunes intermediate
    states which an unrestricted search would have to keep.
    """
    current = {ID: 0}
    k = len(ID)
    tables = list(effects(k, width))
    for n in range(1, width+1):
        following = {}
        for flag, table in enumerate(tables):
            dest = []
            for q in table:
                miss, phase = divmod(q, k+1)
                inside = n <= phase+k*miss < n+k
                dest.append((q if inside else -1) if balanced else phase)
            for row, w in current.items():
                target = tuple(map(dest.__getitem__, row))
                if -1 not in target:
                    following.setdefault(target, 2*w+flag)
        yield following
        current = following


def single(balanced=True):
    """One fixed width for every map of five states. Check each word at raw speed."""
    n = 40 if balanced else 23
    rows = {}
    for length, rows in enumerate(layers(n, balanced), 1):
        if not balanced and length < n:
            count = sum(max(row) < 5 for row in rows)
            require(count < len(ALL), "Earlier uncharged cover")
            if length == 22:
                require(count == 3124 and (3, 4, 3, 1, 2) not in rows, "Expected one omission")
    book = {}
    for f in ALL:
        key = tuple(x+48 for x in f) if balanced else f
        w = format(rows[key], f"0{n}b")
        for i in ID:
            q, hits = raw(5, i, w)
            require(q == f[i] and (not balanced or hits == 32), "Bad single word")
        book[f] = w
    return book
