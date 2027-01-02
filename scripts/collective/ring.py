"""Two rows of phase states on a pair of cross-connected guards.

State indices 0 .. k-1 are L, k .. 2k-1 are R. The top index in each
row is k-1. See Pinwheel.Collective.Feedback.Ring for the proofs.
"""
from dataclasses import dataclass
from functools import cache

from streaming_wire_cases import require
from streaming_transport import MAX_BITS

from .feedback import FIRST, State

KEEP, LEFT, RIGHT, BOTH, SWAP, MERGE = COMMANDS = range(6)


def shifts(a, b):
    return tuple((i < a) + 2*(i < b) for i in range(max(a, b)))


@dataclass(frozen=True)
class Ring:
    m: int

    def __post_init__(self):
        require(type(self.m) is int and 1 <= self.m <= 32, "High duration outside the chip")

    @property
    def k(self):
        return self.m+1

    @property
    def states(self):
        return range(2*self.k)

    @property
    def n(self):
        return 2*self.k+1

    @property
    def period(self):
        return 8*self.m+3

    @property
    def width(self):
        return 5*self.n-2

    @property
    def frame(self):
        return self.width+self.n

    @property
    def limit(self):
        return (6*self.m+5)*len(self.states)

    def length(self, commands, *, monitor=True):
        return self.n+self.frame*commands if monitor else 2*self.n+self.width*commands

    def move(self, x, op):
        row, j = divmod(x, self.k)
        if op < SWAP:
            return row*self.k+(j-((op >> row) & 1)) % self.k
        if op == SWAP:
            return (1-row)*self.k+j if j == self.m else x
        require(op == MERGE, "Unknown instruction")
        return x if not row else self.m if j == self.m else x+1

    def trace(self, ops, x=None):
        x = self.m if x is None else x
        require(x in self.states, "Unknown initial state")
        for op in ops:
            x = self.move(x, op)
            yield x

    def apply(self, ops):
        """Advance *all* possible inputs, independent of the launch state."""
        values = tuple(self.states)
        actions = [tuple(self.move(x, op) for x in self.states) for op in COMMANDS]
        for op in ops:
            values = tuple(map(actions[op].__getitem__, values))
        return values

    @cache
    def code(self, op):
        """Unmonitored equal-length commands. A zero is a disturbance."""
        require(op in COMMANDS, "Unknown instruction")
        w = ["1"]*self.width
        w[4*self.n-2] = "0"
        if op < SWAP:
            w[2*self.n-1] = "0"
            if op & LEFT:
                w[0] = "0"
            if op & RIGHT:
                w[self.n-1] = "0"
        elif op == SWAP:
            w[4*self.n-1] = "0"
        return "".join(w)

    def send(self, local, *, monitor=True):
        """One sender's program. The first symbol also starts the waits."""
        require(self.length(len(local), monitor=monitor) <= MAX_BITS, "TX overflow")
        scan = "1"*self.n
        word = (scan if monitor else "").join(self.code(op) for op in local)
        return scan+word+scan if local or not monitor else scan

    def ports(self, ops, *, monitor=True):
        """A chooses LEFT, B chooses RIGHT. SWAP and MERGE are public."""
        def local(mask):
            return self.send(tuple(op if op >= SWAP else op & mask for op in ops),
                             monitor=monitor)
        return local(LEFT), local(RIGHT)

    def cross(self, x, y, merge):
        """Swap, or send x to y. Other entries remain unchanged."""
        a, b = sorted((x, y))
        require(a < self.k <= b, "Expected opposite rows")
        i, j = a, b-self.k
        before = shifts((i+1) % self.k, (j+1) % self.k)
        after = shifts(self.m-i, self.m-j)
        action = (SWAP,)
        if merge:
            action = (MERGE, RIGHT) + ((SWAP,) if x == a else ())
        return before+action+after

    def pair(self, x, y, merge=False):
        if x == y:
            return ()
        if x//self.k != y//self.k:
            return self.cross(x, y, merge)
        z = self.m if y >= self.k else 2*self.k-1
        escort = self.cross(y, z, False)
        return escort+self.cross(x, z, merge)+escort

    def compile(self, f):
        """Extend a partial assignment, preserving earlier images."""
        f = tuple(f)
        require(len(f) == len(self.states) and all(type(x) is int and x in self.states for x in f),
                "Bad transformation")
        built, taken, ops = list(self.states), set(), []
        for x in reversed(self.states):
            a, b = built[x], f[x]
            merge = b in taken
            ops.extend(self.pair(a, b, merge))
            built = [b if u == a else a if u == b and not merge else u for u in built]
            taken.add(b)
        require(len(ops) <= self.limit and self.apply(ops) == f, "Compiler check failed")
        return tuple(ops)

    def point(self, x):
        row, j = divmod(x, self.k)
        if row:
            return State(5, 0 if j == self.m else 8*j+6, 0, 0, 0, 0)
        return State(1, 8*j+2, 1, 0, 1, 0)

    def raw(self, w, s=FIRST):
        """Independent per-clock recurrence. Supply w after the launch bit."""
        point, scan, _ = self.counted(w, s)
        return point, scan

    def counted(self, w, s):
        c, e, u, v, a, b = s
        left, right = 0, 0
        output = []
        period = self.period
        for ch in w:
            output.append(str(u))
            d = int(ch)
            for x in (d, d, d, 0):
                fire = not c and not x and not v
                take = not e and not x and u
                left += int(fire)
                right += int(take)
                u, v, a, b = a, b, int(1 <= c <= 4), int(1 <= e <= 2)
                c = 5 if fire else max(0, c-1)
                e = period-1 if take else max(0, e-1)
        return State(c, e, u, v, a, b), "".join(output), (left, right)

    @cache
    def bounds(self):
        """Hits over any monitored command, for either owner's choices."""
        counts = [self.counted(self.code(op)+"1"*self.n, self.point(x))[2]
                  for op in COMMANDS for x in self.states]
        return tuple((min(xs), max(xs)) for xs in zip(*counts, strict=True))

    def read(self, scan):
        """Determine row by the first bit, then binary search the index."""
        require(len(scan) == self.n and set(scan) <= {"0", "1"}, "Incomplete scan")
        row = int(scan[0] == "0")
        lo, hi = 0, self.m
        while lo < hi:
            t = (lo+hi+1)//2
            if int(scan[2*t+1]) ^ row:
                hi = t-1
            else:
                lo = t
        return row*self.k+lo

    def decode(self, rx, *, monitor=True):
        require(len(rx) >= 2*self.n, "Missing final scan")
        step = self.frame if monitor else len(rx)-self.n
        require((len(rx)-self.n) % step == 0, "Truncated frame")
        return tuple(self.read(rx[j-self.n:j])
                     for j in range(self.n+step, len(rx)+1, step))

    def tour(self):
        """Euler tour of all five permutations. Insert one merge per state."""
        pending = [list(range(MERGE)) for _ in self.states]
        path = [(self.m, None)]
        reverse = []
        while path:
            previous, op = path[-1]
            if pending[previous]:
                nxt = pending[previous].pop()
                path.append((self.move(previous, nxt), nxt))
            else:
                path.pop()
                if op is not None:
                    reverse.append(op)
        seen = set()
        state = self.m
        for op in reversed(reverse):
            if state not in seen:
                seen.add(state)
                yield MERGE
                if state >= self.k:
                    yield SWAP if state == 2*self.k-1 else RIGHT
            yield op
            state = self.move(state, op)

    def batches(self):
        """At a fresh launch first steer from L(m) to the paused state."""
        limit = (MAX_BITS-self.n)//self.frame
        ops, x = [], self.m
        for op in self.tour():
            if len(ops) == limit:
                yield tuple(ops)
                side, j = divmod(x, self.k)
                ops = ([SWAP] if side else []) + [RIGHT if side else LEFT]*(self.m-j)
            ops.append(op)
            x = self.move(x, op)
        if ops:
            yield tuple(ops)
