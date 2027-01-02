"""Test a changing set of available checkpoints by adjacent sorting.

A slot is (date, residue) on the physical wheel. Unavailable slots
must advance, including the slot at the moving reference. Compilation
depends only on the public layout. Each provider evaluates just its
own threshold tests. No sorting takes place in the guard.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .catalan import parking


@dataclass(frozen=True)
class Slot:
    date: int
    phase: int
    i: int
    j: int


@dataclass(frozen=True)
class Network:
    k: int
    base: int
    dates: int
    slots: tuple[Slot, ...]
    missing: int | None

    def emit(self, rule):
        require(self.missing is None, f"Layout cannot run shift {self.missing}")
        require(parking(rule) and len(rule) == self.k, "Invalid rule for this layout")
        out = [set() for _ in range(self.dates)]
        for s in self.slots:
            if rule[s.i] <= s.j:
                out[s.date].add(s.phase)
        return tuple(map(frozenset, out))


def analyze(k, base, available):
    """Scan any iterable of sets of physical phases that can be held.

    At an exchange x < y, the number of larger labels before x is
    the number that have already crossed it. Update this count in O(1).
    For an incomplete layout return an impossible uniform shift.
    """
    require(type(k) is int and k >= 2 and type(base) is int, "Invalid wheel")
    labels = list(range(k))
    count = [0]*k
    slots = []
    dates = 0
    for t, row in enumerate(available):
        phases = set(row)
        require(all(type(p) is int and 0 <= p < k for p in phases), "Invalid checkpoint")
        dates += 1
        # Process a whole date in increasing moving coordinates.
        # A lowered level cannot move again on the same date.
        for r in range(1, k):
            phase = (base+t+r) % k
            if phase not in phases:
                continue
            x, y = labels[r-1:r+1]
            if x < y:
                j = count[x]
                slots.append(Slot(t, phase, j+x+1, j))
                count[x] += 1
                labels[r-1], labels[r] = y, x
    # If labels[r] < labels[r+1], the larger one should be left
    # of every label below that threshold. That packing failed.
    missing = next((y for x, y in zip(labels, labels[1:]) if x < y), None)
    return Network(k, base, dates, tuple(slots), missing)
