"""Programs over a single shared array of programmable incidences.

A step offers a relation per owner. Keep only common incidences.
No owner or script needs to calculate the intersection or the closure.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .programs import binary


def vector(length, subset):
    return binary(i in subset for i in range(length))


@dataclass(frozen=True)
class Program:
    m: int
    k: int
    taps: tuple[tuple[int, int], ...]
    seed: frozenset[int]
    offers: tuple[tuple[frozenset[tuple[int, int]], ...], ...]

    def __post_init__(self):
        require(self.m > 0 and self.k > 0 and self.owners and self.n, "Empty dimensions")
        require(self.seed <= set(range(self.m)), "Bad seed")
        require(len(set(self.taps)) == len(self.taps)
                and {i for i, _ in self.taps} == set(range(self.m))
                and {b for _, b in self.taps} == set(range(self.k)), "Wiring or initialization")
        require(all(len(rows) == self.n and all(row.issubset(self.taps) for row in rows)
                    for rows in self.offers), "Private schedule")

    @property
    def n(self):
        return len(self.offers[0])

    @property
    def owners(self):
        return len(self.offers)

    def transmit(self):
        """Port order is owner first, then tap. The last bit is a public blank."""
        return tuple(binary(tap in row for row in rows)+"0"
                     for rows in self.offers for tap in self.taps)

    def history(self):
        """Return selected states, reached groups and both sets of events."""
        states, groups, hits = [self.seed], [], []
        for rows in zip(*self.offers, strict=True):
            live = frozenset.intersection(*rows)
            out = {(i, b) for i, b in live if i in states[-1]}
            reached = {b for _, b in out}
            back = {(i, b) for i, b in live if b not in reached}
            states.append(set(range(self.m))-{i for i, _ in back})
            groups.append(reached)
            hits.append((out, back))
        return tuple(vector(self.m, s) for s in states), tuple(vector(self.k, g) for g in groups), hits


def split(m, k, seed, steps, owners=2):
    """Synthetic partition. Rotate who blocks a missing grant. No private input claim."""
    taps = sorted(set.union(*(set(cols) for cols in steps)))
    offers = tuple(tuple(frozenset(t for i, t in enumerate(taps) if t in cols or (i+j) % owners != p)
                         for j, cols in enumerate(steps)) for p in range(owners))
    return Program(m, k, tuple(taps), frozenset(seed), offers)


def trigger(d, h, seed, owners=2):
    """Set position 2d if some pair (2i, 2i+1) is complete. Balance the rounds."""
    require(d > 0 and h > 0, "Need positive pair count and horizon")
    steps = []
    for j in range(h):
        batch = range(j, d, h)
        taps = {(i, i) for i in range(2*d)}
        for word in range(1 << len(batch)):
            b = 2*d+word
            taps.add((2*d, b))
            taps.update((2*i+((word >> pos) & 1), b) for pos, i in enumerate(batch))
        steps.append(taps)
    return split(2*d+1, 2*d+(1 << ((d+h-1)//h)), seed, steps, owners)


def rotate(n, p, seed, owners=2):
    """One-hop propagation in 1+p rounds. Store every pth position first."""
    seed = frozenset(seed)
    require(n >= 3 and p >= 1 and seed <= set(range(n)), "Ring, sweep length or visible seed")
    m = n+(n+p-1)//p
    base = {(i, i) for i in range(m)}
    steps = [base | {(i, n+i//p) for i in range(0, n, p)}]
    for j in reversed(range(p)):
        steps.append(base | {(i if j else n+i//p, (i+1) % n) for i in range(j, n, p)})
    return split(m, m, seed, steps, owners)


def pooled(m, k, seed, knowledge):
    """An owner pulls a grant down for each known subject/attribute incidence."""
    taps = tuple((i, b) for i in range(m) for b in range(k))
    require(all(facts.issubset(taps) for rows in knowledge for facts in rows), "Unsupported fact")
    offers = tuple(tuple(frozenset(taps)-facts for facts in rows) for rows in knowledge)
    return Program(m, k, taps, frozenset(seed), offers)

def inference(n, stop=False):
    """Offer a candidate per context, with two requirements supplied separately.

    Subjects 0 and 1 disprove requirements 1 and 0 on the first step.
    From then on, i-1 is needed for 0 and some past gain for 1. Everyone
    selected shares 2 and 3. Only the union supplies both to a new subject.
    Stop by adding one fact on the first step.
    """
    require(n > 0, "Empty cascade")
    knowledge = ([], [])
    for i in range(2, n+2):
        first = {i-1, i}
        second = {0, i} if i == 2 else set(range(2, i+1))
        knowledge[0].append({(0, 3), (1, 3)} | {(v, 2) for v in range(i+1)} |
                            {(v, 0) for v in range(n+2) if v not in first})
        knowledge[1].append({(0, 2), (1, 2)} | {(v, 3) for v in range(i+1)} |
                            {(v, 1) for v in range(n+2) if v not in second})
        if i == 2 and stop:
            knowledge[0][-1].add((1, 0))
    return pooled(n+2, 4, {0, 1}, knowledge)
