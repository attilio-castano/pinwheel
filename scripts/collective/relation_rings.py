"""Program products of Boolean matrices with rotating subsets.

In each physical bank the entry at wire z at step t has logical address
(z+t) modulo the bank length. A bridge reads before rotation and writes
into the receiving ring one position back. The code is a permutation
with public holes, independently applicable to each supplier's matrix.
"""
from dataclasses import dataclass
from math import gcd

from streaming_wire_cases import require

from .programs import binary, bits
from .relations import Board


@dataclass(frozen=True)
class Rings:
    p: int
    q: int
    lanes: int  # available bridges per direction

    def __post_init__(self):
        require(all(type(n) is int and n > 0 for n in (self.p, self.q, self.lanes)), "Bad ring")
        require(self.lanes >= self.classes, "A residue class is unreachable")

    @property
    def classes(self):
        return gcd(self.p, self.q)

    @property
    def period(self):
        return self.p*self.q//self.classes

    @property
    def height(self):
        k = self.lanes//self.classes
        return (self.period+k-1)//k

    def taps(self):
        """(A offset, B offset, number of contacts). Drop surplus lanes."""
        return tuple((x % self.p, (x+c) % self.q, min(self.height, self.period-x))
                     for c in range(self.classes) for x in range(0, self.period, self.height))

    def shape(self, block):
        return (self.q, self.p) if block % 2 else (self.p, self.q)

    def address(self, tap, t):
        a, b, _ = tap
        i, j = (a+t) % self.p, (b+t) % self.q
        return (j, i) if t//self.height % 2 else (i, j)

    def contacts(self, block):
        h = self.height
        for j in range(h):
            for k, tap in enumerate(self.taps()):
                if j < tap[2]:
                    t = block*h+j
                    yield k, t, self.address(tap, t)

    def encode(self, stack):
        """Two directions per lane, with only one programmed on each crossing."""
        require(stack and all(len(bits(w)) == self.p*self.q for w in stack), "Wrong matrix")
        h = self.height
        data = [["0"]*(len(stack)*h) for _ in range(2*len(self.taps()))]
        for b, word in enumerate(stack):
            _, width = self.shape(b)
            for k, t, (i, j) in self.contacts(b):
                data[2*k+b % 2][t] = word[i*width+j]
        return tuple("".join(row) for row in data)

    def board(self, seed, stacks):
        """Program a run. A single RX per lane and direction suffices for all vectors."""
        require(stacks and all(len(s) == len(stacks[0]) for s in stacks), "Incompatible programs")
        require(all(type(i) is int and 0 <= i < self.p for i in seed), "Seed outside first bank")
        r, h = len(stacks), self.height
        n = h*len(stacks[0])
        edges, groups = [], []
        for c, (size, start) in enumerate(((self.p, 0), (self.q, self.p))):
            edges.extend((start+i, start+(i-1) % size, c) for i in range(size))
            # Erase the sending ring exactly on its last rotation.
            groups.append((binary(t//h % 2 != c or t % h < h-1 for t in range(n)),))
        taps = [None, None]
        groups.extend(zip(*(self.encode(stack) for stack in stacks), strict=True))
        for k, (a, b, _) in enumerate(self.taps()):
            for side, (tail, head) in enumerate(((a, self.p+(b-1) % self.q), (self.p+b, (a-1) % self.p))):
                edges.append((tail, head, 2+2*k+side))
                taps.extend([head]+[None]*(r-1))
        return Board(self.p+self.q, tuple(edges), frozenset(seed), tuple(groups), tuple(taps))

    def read(self, depth, owners, replies):
        """Read only the returns, with no test of the programmed bits or intermediate state."""
        require(owners > 0 and len(replies) == 2+2*owners*len(self.taps())
                and all(len(bits(s)) == depth*self.height for s in replies), "Bad replies")
        result = []
        for b in range(depth):
            _, width = self.shape(b)
            row = [None]*width
            for k, t, (_, j) in self.contacts(b):
                row[j] = replies[2+(2*k+b % 2)*owners][t]
            require(None not in row, "Unread destination")
            answer = "".join(row)
            for k in (0, 1):
                require((replies[k][(b+1)*self.height-1] == "1") == ("1" in answer), "Bad union")
            result.append(answer)
        return tuple(result)

    def product(self, seed, stacks):
        """Boolean matrix products, without a meeting schedule or pulses."""
        current = set(seed)
        answers = []
        for b, tables in enumerate(zip(*stacks, strict=True)):
            _, width = self.shape(b)
            current = {j for j in range(width) if any(
                all(table[i*width+j] == "1" for table in tables) for i in current)}
            answers.append(binary(j in current for j in range(width)))
        return tuple(answers)

    def check(self, seed, stacks):
        """Each crossing's whole vector, the empty other bank, and serial readout."""
        board = self.board(seed, stacks)
        history = board.history()[0]
        expected = self.product(seed, stacks)
        for b, word in enumerate(expected):
            t = self.height*(b+1)
            start = 0 if b % 2 else self.p
            physical = {start+(i-t) % len(word) for i, bit in enumerate(word) if bit == "1"}
            require(history[t] == physical, "Shifted product")
        observed = self.read(len(expected), len(stacks), board.replies(history))
        require(expected == observed, "Incorrect recovered vector")
        return board, expected
