"""Private veto tables for the first marker. The plan is independent of the policy."""
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations

from streaming_transport import MAX_BITS
from streaming_wire_cases import require


@dataclass(frozen=True)
class Lane:
    period: int
    start: int         # relative to epoch, possibly negative
    cells: tuple       # ignored cells release

    def __post_init__(self):
        require(self.period in (3, 4) and 0 < len(self.cells) <= MAX_BITS and
                (self.period != 3 or len(self.cells) <= 64), "Unserviceable table lane")

    def word(self, veto):
        return "".join("0" if key in veto else "1" for key in self.cells)

    def emit(self, veto, epoch, length):
        start = epoch+self.start
        end = start+self.period*len(self.cells)
        require(0 <= start <= end <= length, "Short policy window")
        reject = b"\1"*(self.period-1)+b"\0"
        data = b"".join(reject if x == "0" else bytes(self.period) for x in self.word(veto))
        return bytes(start)+data+bytes(length-end)


def combine(signals, length):
    x = 0
    for row in signals:
        require(len(row) == length, "Mismatched policy lengths")
        x |= int.from_bytes(row, "little")
    return x.to_bytes(length, "little")


def groups(period, pairs):
    """Place at most one TX per residue, trimming unused ends."""
    for residue in range(period):
        row = {t: key for t, key in pairs if t % period == residue}
        if row:
            a, b = min(row), max(row)
            yield Lane(period, a, tuple(row.get(t) for t in range(a, b+1, period)))


def four(rows):
    """Smallest number of residues for the chosen per-address three-tick vetoes."""
    if not rows:
        return ()
    for k in range(1, 5):
        valid = []
        for rs in combinations(range(4), k):
            selected = []
            for key, starts in rows:
                t = next((x for x in starts if x % 4 in rs), None)
                if t is None:
                    break
                selected.append((t, key))
            else:
                valid.append(tuple(groups(4, selected)))
        if valid:
            return min(valid, key=lambda lanes: sum(len(l.cells) for l in lanes))
    raise RuntimeError("No four-clock encoding")


@lru_cache(maxsize=16)
def plan(profile):
    """All sponsor controls use only one EXCHANGE for each three-clock lane."""
    required = {}
    span = min(3, profile.gap)
    for s, key in profile.codes.items():
        for t in range(1-s, 1-s+span):
            require(required.setdefault(t, key) == key, "Policy address collision")
    short, ordinary = [], []
    for s, key in profile.codes.items():
        t = 1-s
        if span == 2 and key[0] == 1:
            short.append((t, key))
        else:
            starts = tuple(a for a in range(t+span-3, t+1)
                           if all(required.get(x, key) == key for x in range(a, a+3)))
            require(starts, "No room for an isolated veto")
            ordinary.append((key, starts))
    lanes = (*groups(3, short), *four(ordinary))
    # Verify the support of each independently switched bit. At an addressed
    # time exactly its own policy variable may have a veto, and it must occur.
    cover = {}
    for lane in lanes:
        for j, key in enumerate(lane.cells):
            if key is not None:
                a = lane.start+lane.period*j
                for u in range(a, a+lane.period-1):
                    cover.setdefault(u, set()).add(key)
    require(all(cover.get(t) == {v} for t, v in required.items()), "Missing or extra veto")
    return lanes


def table(profile, vetoes, epoch, length):
    require(vetoes, "Missing policy owners")
    keys = set(profile.codes.values())
    lanes = plan(profile)
    require(all(v <= keys for v in vetoes), "Unknown sponsor address")
    return combine((lane.emit(v, epoch, length) for v in vetoes for lane in lanes), length)
