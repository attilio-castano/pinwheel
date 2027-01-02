"""Fold the forward and return relation onto one permission per tap.

Each step first reads A and writes new arrivals into B. Then B rotates.
Only in a reverse step can B also send to A. Both kinds of bridge see
the same permission. The time of its assertion selects the direction.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .programs import binary
from .relation_rings import Rings
from .relations import Board


@dataclass(frozen=True)
class Turn:
    rings: Rings
    board: Board
    half: int = 4

    @classmethod
    def compile(cls, rings, seed, stacks, half=4):
        require(type(half) is int and 4 <= half <= 8, "Half-period range")
        raw = rings.board(seed, stacks)
        require(not len(stacks[0]) % 2, "Need complete round trips")
        return cls(rings, raw, half)

    @property
    def period(self):
        return 2*self.half

    @property
    def n(self):
        return self.board.n

    @property
    def depth(self):
        return self.n//self.rings.height

    @property
    def owners(self):
        return len(self.board.controls[2])

    def transmit(self):
        """Public rotations, public direction marks, then one lane per owner."""
        a, b, *cols = self.board.controls
        out = [a[0]+"0", b[0]+"0"]
        for direction in (0, 1):
            out.append(binary(j//self.rings.height % 2 == direction for j in range(self.n+1)))
        for left, right in zip(cols[::2], cols[1::2], strict=True):
            for i, (x, y) in enumerate(zip(left, right, strict=True)):
                blank = "1" if i and self.half > 4 else "0"
                out.append(binary(m == "1" or n == "1" for m, n in zip(x, y, strict=True))+blank)
        return tuple(out)

    def observe(self):
        """Reserve a union receiver per owner. Use the rest for last writes."""
        r = self.rings
        addresses = sorted({(a-1) % r.p for a, _, _ in r.taps()} |
                           {r.p+b for _, b, _ in r.taps()})
        size = len(r.taps())
        return tuple(([None]+addresses+[None]*size)[:size])

    def read(self, columns):
        """One owner's observations at raw t+1 (A) or t−3 (B)."""
        require(len(columns) == len(self.observe()) and
                all(len(w) == self.n+1 for w in columns), "Bad return length")
        obs = dict(zip(self.observe(), columns, strict=True))
        require(all(w == obs[v] for v, w in zip(self.observe(), columns, strict=True)), "RX copies")
        r, out = self.rings, []
        for c in range(self.depth):
            row = [None]*r.shape(c)[1]
            for k, j, (_, v) in r.contacts(c):
                a, b, _ = r.taps()[k]
                line = (a-1) % r.p if c % 2 else r.p+b
                # An unwatched later write invalidates an earlier reading.
                row[v] = obs[line][j+1] if line in obs else None
            out.append(None if None in row else "".join(row))
        return obs[None][-1] == "1", tuple(out)

    def links(self):
        """Physical tail and physical head. Permit indices address lanes."""
        r = self.rings
        for u, v, _ in self.board.links[:self.board.size]:
            yield u, v, None
        for i, (a, b, _) in enumerate(r.taps()):
            yield a, r.p+b, i
            yield r.p+b, (a-1) % r.p, i

    def history(self):
        """Check each half-step against ordinary simultaneous rotation."""
        r, size = self.rings, self.board.size
        rot_a, rot_b, ab, ba, *data = self.transmit()
        history, _ = self.board.history()
        a, b = set(self.board.seed), set()
        links = tuple(self.links())
        states, fired = [], []
        for j in range(self.n):
            permitted = {i for i in range(len(r.taps())) if all(
                w[j] == "1" for w in data[i*self.owners:(i+1)*self.owners])}
            across = [k for k in range(size, len(links), 2) if ab[j] == "1" and
                      links[k][0] in a and links[k][2] in permitted]
            b.update(links[k][1] for k in across)
            back = [k for k in range(size+1, len(links), 2) if ba[j] == "1" and
                    links[k][0] in b and links[k][2] in permitted]
            states.append((frozenset(a), frozenset(b)))
            now = ((a if rot_a[j] == "1" else set()) | (b if rot_b[j] == "1" else set()) |
                   set(across) | set(back))
            fired.append(frozenset(now))
            a = {links[k][1] for k in now if links[k][1] < r.p}
            b = {links[k][1] for k in now if r.p <= k < size}
            require(a | b == history[j+1], "Fold changed a product")
        require(not b, "B residue")
        return states+[(frozenset(a), frozenset())], fired

    def replies(self, states):
        """Logical samples on all private streams, including the blank."""
        def record(v):
            if v is None:
                return binary(a for a, _ in states)
            if v < self.rings.p:
                return binary(v in a for a, _ in states)
            return "0"+binary(v in b for _, b in states[:-1])
        return tuple(record(v) for v in self.observe())
