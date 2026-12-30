"""Construct ordered pairs of maps and verify the entire library from raw ticks.

Run with PYTHONPATH=scripts python3.12 -B -m collective.retry_routes
for the larger five-state search and lower bound. No disk cache is needed.
"""
from array import array
from collections import defaultdict
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
from json import dumps

from streaming_wire_cases import require
from .retry import Pair, REVERSE, SWAP, raw, single
from .retry_bounds import shortest


@dataclass(frozen=True)
class Action:
    phase: int
    low: str
    high: str
    left: tuple
    right: tuple

    def words(self, k, t):
        wait = "0"*((self.phase-t) % k)
        return Pair(wait+self.low, wait+self.high)


def actions(k):
    """Neighbor moves in coordinates relative to a succession of zero frames."""
    identity = tuple(range(k))
    merge = [tuple(j+1 if i == j else i for i in identity) for j in range(k-1)]
    for j in range(k-1):
        swap = tuple(j+1 if i == j else j if i == j+1 else i for i in identity)
        yield Action(k-1-j, "00", "10", identity, merge[j])
        yield Action(k-1-j, "10", "10", merge[j], merge[j])
        yield Action(k-2-j, "000", "110", identity, swap)
        yield Action(k-2-j, "010", "110", merge[j], swap)
        yield Action(k-2-j, "110", "110", swap, swap)
        if j+2 < k:
            yield Action(k-2-j, "100", "110", merge[j+1], swap)


def relative(k, t, w):
    """Forget the proposed action. Run actual clocks from each position at time t.

    Coordinate x stands for phase (x+t) mod k with floor((x+t)/k)
    misses. The new coordinate is uniquely recoverable from the result.
    """
    out = []
    for x in range(k):
        missed, q = divmod(t+x, k)
        y, h = raw(k, q, w)
        z = y+k*(missed+len(w)-h)-(t+len(w))
        require(y < k and 0 <= z < k, "Left the represented interval")
        out.append(z)
    return tuple(out)


class Routes:
    def __init__(self, k=5):
        require(3 <= k <= 5, "This search is sized for 3 to 5 states")
        self.k = k
        self.maps = tuple(product(range(k), repeat=k))
        self.count = len(self.maps)
        self.index = {x: i for i, x in enumerate(self.maps)}
        self.root = self.index[tuple(range(k))]*(self.count+1)
        self.ops = tuple(actions(k))
        self.time = bytearray([255])*self.count**2
        # Flat receipt indexed by target. Store predecessor and action number.
        self.parent = array("I", [0])*len(self.time)
        self.time[self.root] = 0
        self.width = 0

    def table(self, op):
        return [self.index[tuple(map(op.__getitem__, x))] for x in self.maps]

    def build(self):
        """Arrival times dominate later ones, since waiting is always allowed.

        A transition can only add equalities of inputs. Process the
        finer partitions first. Within a pair of partitions use ordinary
        positive-length shortest paths on at most 120 x 120 vertices.
        """
        k, m = self.k, self.count
        parts = defaultdict(list)
        for i, f in enumerate(self.maps):
            parts[tuple(f.index(x) for x in f)].append(i)
        order = sorted(parts, key=lambda x: -len(set(x)))
        ops = [(a.phase, len(a.low), self.table(a.left), self.table(a.right)) for a in self.ops]
        moves = [[(n, width+(p-t) % k, x, y) for n, (p, width, x, y) in enumerate(ops)]
                 for t in range(k)]
        times, parent = self.time, self.parent
        for left in order:
            for right in order:
                group = [[] for _ in range(255)]
                for i in parts[left]:
                    for j in parts[right]:
                        t = times[i*m+j]
                        if t < 255:
                            group[t].append((i, j))
                a, b = set(parts[left]), set(parts[right])
                for t, active in enumerate(group):
                    for i, j in active:
                        index = i*m+j
                        if times[index] != t:
                            continue
                        for n, dt, lo, hi in moves[t % k]:
                            x, y = lo[i], hi[j]
                            target = x*m+y
                            if t+dt < times[target]:
                                times[target] = t+dt
                                parent[target] = index*len(ops)+n
                                if x in a and y in b:
                                    group[t+dt].append((x, y))
        require(255 not in times, "Some pairs are missing")
        self.width = (max(times)+k-1)//k*k
        return self

    def check(self):
        """Every receipt must point strictly backward to a checked raw transition.

        This verification is independent of the search order and of the
        neighbor operations assumed by build. Compare each pair of image
        tuples via cached maps computed only from the underlying clocks.
        """
        k, m = self.k, self.count
        require(self.width % k == 0 and self.time[self.root] == 0 and
                len(self.time) == len(self.parent) == m*m, "Invalid dimensions")
        moves = []
        for t in range(k):
            rows = []
            for a in self.ops:
                w = a.words(k, t)
                require(len(w.low) == len(w.high) and
                        all(x <= y for x, y in zip(w.low, w.high)), "Unordered action")
                rows.append((len(w.low), self.table(relative(k, t, w.low)),
                             self.table(relative(k, t, w.high))))
            moves.append(rows)
        for t in range(self.width+1):
            require(relative(k, t, "0"*(self.width-t)) == tuple(range(k)), "Bad padding")
        times, n = self.time, len(self.ops)
        for i, code in enumerate(self.parent):
            if i == self.root:
                continue
            before, op = divmod(code, n)
            t = times[before]
            dt, x, y = moves[t % k][op]
            if not (t < times[i] <= self.width and t+dt == times[i] and
                    x[before//m]*m+y[before % m] == i):
                raise RuntimeError(f"Invalid route to row {i}")
        return sha256(times).hexdigest()

    def lookup(self, f, g):
        i = self.index[f]*self.count+self.index[g]
        pad = "0"*(self.width-self.time[i])
        left, right = pad, pad
        while i != self.root:
            j, op = divmod(self.parent[i], len(self.ops))
            require(self.time[j] < self.time[i], "Invalid predecessor")
            w = self.ops[op].words(self.k, self.time[j])
            left, right = w.low+left, w.high+right
            i = j
        result = Pair(left, right)
        require(len(left) == self.width, "Wrong length")
        result.check(f, g, self.width-self.width//self.k)
        return result


def audit():
    for balanced in (False, True):
        words = single(balanced)
        print(dumps(dict(balanced=balanced, words=len(words),
                         sha256=sha256("".join(words.values()).encode()).hexdigest())), flush=True)
    print(dumps(shortest()), flush=True)
    for k, width in ((3, 21), (4, 40), (5, 55)):
        book = Routes(k).build()
        require(book.width == width, "Unexpected pair width")
        digest = book.check()
        # Replay full programs from raw ticks as well, including every map
        # in both positions and each of the last arrivals.
        for i, f in enumerate(book.maps):
            book.lookup(f, book.maps[-i-1])
        last = max(book.time)
        for i, t in enumerate(book.time):
            if t == last:
                book.lookup(book.maps[i//book.count], book.maps[i % book.count])
        print(dumps(dict(states=k, pairs=len(book.time), width=book.width,
                         latest=last, times_sha256=digest)), flush=True)
    print(dumps(vars(book.lookup(REVERSE, SWAP))))


if __name__ == "__main__":
    audit()
