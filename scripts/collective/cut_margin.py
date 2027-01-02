"""How many programmable slots can be lost *before* compilation?

Addresses use (date, physical phase). The slow reference computes
an exact minimum obstructing set even on irregular calendars.
The fast calculation is for alternating lists of adjacent cuts.
"""
from dataclasses import dataclass
from itertools import combinations

from streaming_wire_cases import require


@dataclass(frozen=True)
class Slot:
    date: int
    phase: int
    cut: int

    @property
    def address(self):
        return self.date, self.phase


def slots(k, b, available):
    require(type(k) is int and k >= 2 and type(b) is int, "Invalid wheel")
    for t, row in enumerate(available):
        for r in range(1, k):
            x = (b+t+r) % k
            if x in row:
                yield Slot(t, x, r)


def calendar(k, b, n):
    require(k >= 3 and k % 2 and type(n) is int and n >= 0, "Invalid booking layout")
    return tuple(slots(k, b, [set(range(0, k, 2))]*n))


def duration(k, losses):
    require(type(k) is int and k >= 3 and k % 2 and
            type(losses) is int and losses >= 0, "Invalid repair budget")
    return k-1+2*losses-losses//((k+1)//2)


def obstruction(k, path):
    """Minimum deletions by tracing a failed prefix count backwards.

    For a threshold d and a cut r, seek H(d,r)<z. The incoming
    requirement on a kept comparator can use either neighbor.
    An erased one keeps the old requirement at cost one. Empty
    margins at the ends have fixed counts. Return removed slots.
    """
    require(all(1 <= s.cut < k for s in path), "Invalid cut")
    answer = None
    for d in range(1, k):
        # missing keys are impossible failures
        best = {(r, z): () for r in range(1, k) for z in range(max(0, r-d)+1, min(r, k-d)+1)}
        for s in path:
            r = s.cut
            for z in range(max(0, r-d)+1, min(r, k-d)+1):
                right = best.get((r+1, z))
                left = best.get((r-1, z-1))
                best[r, z] = min((x for x in (left, right, best[r, z]+(s,)) if x is not None),
                                 key=len)
        lost = best[k-d, k-d]
        if answer is None or len(lost) < len(answer):
            answer = lost
    return answer


def reserve(k, path):
    """Exact budget on alternating cuts. Negative means incomplete."""
    require(k >= 2, "Invalid width")
    labels = list(range(k))
    last = [None]*k
    spare = [0]*k
    for s in path:
        r = s.cut
        require(1 <= r < k, "Invalid cut")
        for pair in (r-1, r):
            if 1 <= pair < k-1:
                require(last[pair] != r, "Non-alternating input")
                last[pair] = r
        if labels[r-1] < labels[r]:
            labels[r-1], labels[r] = labels[r], labels[r-1]
            spare[r] = 0
        else:
            spare[r] += 1
    return min(spare[1:]) if labels == list(reversed(range(k))) else -1


def diagonals(k, losses):
    """Select a robust sublayout of the shortest aligned calendar.

    Index each cut by its occurrence, omitting any excess tail, and
    apply the type A multi-cluster correspondence. Polygon vertices
    run from 0 through k+2*losses-1 in clockwise order.
    """
    n = duration(k, losses)
    require(losses >= 1, "Need a positive reserve")
    polygon = k+2*losses
    seen = [0]*k
    chords = {}
    for slot in calendar(k, 0, n):
        r = slot.cut
        index = seen[r]
        seen[r] += 1
        if index >= k//2+int(r % 2 == 0)+losses:
            continue
        # The Coxeter element lists the even cuts before the odd cuts.
        a = (index+(r-1)//2) % polygon
        b = (index-losses-1-r//2) % polygon
        chords[slot] = (min(a, b), max(a, b))
    require(len(chords) == len(set(chords.values())) == (k-1)*(k+2*losses)//2,
            "Wrong diagonal correspondence")
    return chords


def cross(a, b):
    x, y = a
    u, v = b
    return x < u < y < v or u < x < v < y


def forbidden(chords, losses):
    """A (losses+1)-crossing among the disabled slots obstructs this sublayout."""
    for group in combinations(chords, losses+1):
        if all(cross(a, b) for a, b in combinations(group, 2)):
            return group
    return None
