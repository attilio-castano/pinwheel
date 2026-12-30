"""Centered sampling of a shared supply and a delayed veto.

The four endpoints of one party have a common launch. Only the shared
line has delays. An incoming copy of D can resolve different arrivals
from each party. Units are pre-edge clocks at the same frequency.
"""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_wire_cases import require

from .compatibility import BODY, Roles
from .final_veto import Wave, images, offers, pulse, wait
from .programs import HALT, binary


@dataclass(frozen=True)
class Window:
    c: int
    phases: tuple[int, ...]
    delays: tuple[tuple[int, ...], ...]  # receiver first, then sender

    def __post_init__(self):
        require(self.c in (1, 2, 3), "Need a radius of 1, 2 or 3")
        require(self.r >= 2 and len(self.delays) == self.r, "Participant count")
        for d, row in zip(self.phases, self.delays, strict=True):
            require(len(row) == self.r and all(type(x) is int and 0 <= x <= 16
                    for x in (*row, d)), "Invalid clock/delay")

    @property
    def r(self):
        return len(self.phases)

    @property
    def period(self):
        return 2*self.c+2

    def end(self, k):
        return BODY+self.period*k

    def read(self, k):
        return self.end(k)+8+self.c

    def deadline(self, k):
        return self.end(k)+17+2*self.c

    def skew(self):
        return max(abs(self.phases[i]-self.phases[j]-self.delays[i][j])
                   for i in range(self.r) for j in range(self.r))

    def programs(self):
        c = self.c
        supply = Cell(low_cycles=c, high_cycles=c+1, low_enabled=4,
                      transmit=True, tx_invert=True, tx_enable_mode=True)
        demand = Cell(low_cycles=c+1, high_cycles=c, low_enabled=1, high_enabled=4,
                      transmit=True, tx_enable_mode=True)
        # The two output-2 enables suppress private Y on each side
        # of the center. Neither participates in the shared D.
        quiet = Instruction("pulse", Cell(low_enabled=1, high_enabled=1))
        veto = Instruction("pulse", Cell(high_cycles=2*c+1, high_enabled=2))
        cover = Instruction("pulse", Cell(low_cycles=4-c, high_cycles=2*c+1, high_enabled=1))
        o = lower([wait(), Instruction("stream", supply), pulse(7+c, 2), cover, HALT])
        n = lower([Instruction("stream", demand), quiet, wait(Guard(1, 0)), veto, HALT])
        a, r = images(1, marker=False)[2:]
        return (o, n, a, r)*self.r

    def sources(self, roles, size, first):
        k, c = roles.width, self.c
        groups = []
        stopped = [-1]*(4*self.r)
        for i, (row, d) in enumerate(zip(roles.items, self.phases, strict=True)):
            end = self.end(k)+d
            o, n, a, r = (bytearray(size) for _ in range(4))
            o[94+d:end] = bytes([4])*(end-d-94)
            n[92+d:end+4] = bytes([1])*(end+4-d-92)
            for j, trit in enumerate(row):
                start = BODY+d+self.period*j
                for h in range(2*c+1):
                    o[start+h] = int(trit == "2") | (4 if h < c else 0)
                    n[start+h] = int(trit != "0") | (4 if h > c else 0)
            o[self.read(k)+d] = 2
            o[end+15:end+16+2*c] = bytes([1])*(2*c+1)
            idle = 91+d if first else 0
            a[idle:92+d] = bytes([1])*(92+d-idle)
            groups.append((o, n, a, r))
            stopped[4*i] = end+16+2*c
            stopped[4*i+3] = self.read(k)+d+4
        return groups, stopped

    def ticks(self, roles, first=True):
        """Resolve every D sample from actual drives and previous events."""
        require(len(roles.items) == self.r, "Inconsistent party count")
        k, c = roles.width, self.c
        size = self.deadline(k)+max(self.phases)+max(map(max, self.delays))
        groups, stopped = self.sources(roles, size, first)
        raw = [bytearray(size) for _ in range(4*self.r)]
        lines = [bytearray(size) for _ in self.phases]
        hits = [-1]*self.r
        incoming = [[(o, n, d) for (o, n, _, _), d in zip(groups, row, strict=True)]
                    for row in self.delays]
        for t in range(size):
            for i, (o, n, a, _) in enumerate(groups):
                high = not any(t >= d and ((s[t-d] & 1) or (v[t-d] & 2))
                               for s, v, d in incoming[i])
                lines[i][t] = high
                y = not ((n[t] & 5) or (o[t] & 4))
                raw[4*i][t] = 3
                raw[4*i+1][t] = 3-a[t]
                raw[4*i+2][t] = int(high)+2*int(y)
                raw[4*i+3][t] = int(high)+2*int(not (o[t] & 2))
                if hits[i] >= 0 or t < 98+self.phases[i] or not (high and y):
                    continue
                hits[i] = t
                a[t+5:] = bytes([1])*(size-t-5)
                poll = max(t+5, self.end(k)+self.phases[i]+2)
                stop = poll+7+2*c
                require(stop < size, "Pulse overruns deadline")
                n[poll+6:stop] = bytes([2])*(2*c+1)
                stopped[4*i+1] = stop
                stopped[4*i+2] = t+4
        require(min(hits) >= 0, "Unfinished sensor")
        bits = binary(line[self.read(k)+d] for d, line in zip(self.phases, lines, strict=True))
        w = Wave([a for g in groups for a in g], raw, stopped, hits, bytearray().join(lines))
        return w, bits

    def predict(self, roles: Roles, first=True):
        require(self.skew() <= self.c, "Outside the sampling window")
        w, bits = self.ticks(roles, first)
        union = offers(roles)
        for i, (row, d) in enumerate(zip(roles.items, self.phases, strict=True)):
            hit = next((BODY+self.period*j+self.c for j, trit in enumerate(row)
                        if trit == "0" and union[j] == "0"), self.end(roles.width)+4)
            require(w.hits[i] == d+hit, "Wrong local detection")
        require(bits == str(int(roles.answer()))*self.r, "Wrong decision")
        return w, bits
