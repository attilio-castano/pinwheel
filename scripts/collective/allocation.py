"""Allocation in resource order with requester priorities and capacities.

The oracle sweeps the resources. The pipeline instead puts a whole requester
at each stage. The stability check takes a proposed allocation independently
of either procedure.
"""
from dataclasses import dataclass

from streaming_wire_cases import require


@dataclass(frozen=True)
class Market:
    grants: tuple[str, ...]
    wants: tuple[str, ...]
    caps: tuple[int, ...]

    def __post_init__(self):
        require(self.grants and self.wants and self.n and len(self.caps) == self.depth,
                "Empty market or missing capacity")
        require(all(len(s) == self.n and set(s) <= {"0", "1"} for s in self.grants+self.wants),
                "Inconsistent calendars")
        require(all(type(c) is int and 0 <= c <= self.n for c in self.caps), "Capacity out of range")

    @property
    def n(self):
        return len(self.grants[0])

    @property
    def depth(self):
        return len(self.wants)

    def offered(self, j):
        return all(s[j] == "1" for s in self.grants)

    def scan(self):
        """Any window may close without an award. Record first missed chances too."""
        awards = [[] for _ in self.wants]
        spills = [None]*self.depth
        supply = 0
        for j in range(self.n):
            if self.offered(j):
                supply += 1
                for i, word in enumerate(self.wants):
                    if word[j] == "1":
                        if len(awards[i]) < self.caps[i]:
                            awards[i].append(j)
                            break
                        if spills[i] is None:
                            spills[i] = j
        return tuple(map(tuple, awards)), tuple(spills), supply

    def stable(self, awards):
        """Feasibility and absence of a mutually preferred pair."""
        if len(awards) != self.depth:
            return False
        owner = [self.depth]*self.n
        for i, rows in enumerate(awards):
            if len(rows) > self.caps[i]:
                return False
            for j in rows:
                if (type(j) is not int or not 0 <= j < self.n or owner[j] < self.depth
                        or not self.offered(j) or self.wants[i][j] != "1"):
                    return False
                owner[j] = i
        for i, rows in enumerate(awards):
            limit = self.n if len(rows) < self.caps[i] else max(rows, default=0)
            if any(self.offered(j) and owner[j] > i and self.wants[i][j] == "1" for j in range(limit)):
                return False
        return True

    def pipeline(self):
        """Expected event indices, including all terminal events in the dummy tail."""
        live = [j for j in range(self.n) if self.offered(j)]
        ghost = self.n
        for want, cap in zip(self.wants, self.caps, strict=True):
            # Every incoming dummy from 'ghost' onwards is available.
            def drain(rows):
                return tuple(rows)+tuple(range(ghost, ghost+self.n+1-len(rows)))

            carry = drain(live)
            compatible = [j for j in live if want[j] == "1"]
            claims = drain(compatible)[:cap+1]
            taken = set(compatible[:cap])
            live = [j for j in live if j not in taken]
            ghost += cap-len(taken)
            yield carry, claims, drain(live)
