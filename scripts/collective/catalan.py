"""Compile privately held monotone rules to one shared guard.

Simultaneous transmission gives pointwise minimum. Later frames apply
their functions to the preceding answer without a read or restart.
"""
from dataclasses import dataclass
from functools import cached_property

from streaming_wire_cases import require

from .holds import Wheel, days, value


def ordered(f):
    return (type(f) is tuple and len(f) >= 2 and
            all(type(y) is int and 0 <= y < len(f) for y in f) and
            all(x <= y for x, y in zip(f, f[1:])))


def parking(f):
    return ordered(f) and all(y <= i for i, y in enumerate(f))


def meet(group):
    require(group and all(ordered(f) and len(f) == len(group[0]) for f in group),
            "Incompatible rules")
    return tuple(map(min, zip(*group, strict=True)))


def then(f, g):
    require(ordered(f) and ordered(g) and len(f) == len(g), "Incompatible order")
    return tuple(g[i] for i in f)


@dataclass(frozen=True)
class Cell:
    i: int
    j: int
    position: int
    first: int
    last: int
    date: int


@dataclass(frozen=True)
class Frame:
    wheel: Wheel
    base: int
    size: int

    def __post_init__(self):
        require(type(self.base) is int and type(self.size) is int and self.size >= 1,
                "Invalid frame")

    @property
    def k(self):
        return self.wheel.k

    @cached_property
    def cells(self):
        """One distinct (date, position) per threshold A(i)>j."""
        k, b = self.k, self.base
        waits = set(self.wheel.waits)
        turn, residue = divmod(b, k)
        index = turn*len(waits)+sum(h < residue for h in waits)
        cells = []
        used = set()
        for difference in range(1, k):
            previous = (b+difference-1) % k in waits
            index += int(previous)
            for j in range(k-difference):
                i = j+difference
                p = self.wheel.stop(index+j)
                first, last = p-b-i, p-b-j
                require(0 <= first < last <= self.size, "Frame too short for this alignment")
                t = last-1 if previous else first
                require((t, p % k) not in used, "Repeated threshold cell")
                used.add((t, p % k))
                cells.append(Cell(i, j, p, first, last, t))
        return tuple(cells)

    def emit(self, f):
        """Compile one local rule, with no reference to other senders."""
        require(parking(f) and len(f) == self.k, "Expected a decreasing monotone map")
        held = [set() for _ in range(self.size)]
        for c in self.cells:
            if f[c.i] <= c.j:
                held[c.date].add(c.position % self.k)
        return tuple(map(frozenset, held))

    def read(self, row, i):
        return value(row, self.base+i)-self.base-self.size


def book_frame(k, base, size):
    require(type(k) is int and k >= 3 and k % 2, "Booking needs odd width")
    return Frame(Wheel(k, tuple(range(0, k, 2))), base, size)


def chain(k, depth):
    """Launch at 0 for logical k−1. Save one date on each of the first two frames."""
    require(type(depth) is int and depth > 0, "Empty chain")
    base, frames = 1-k, []
    for layer in range(depth):
        frame = book_frame(k, base, k-1 if layer < 2 else k)
        frames.append(frame)
        base += frame.size
    return tuple(frames)


def encode(frames, rules, *, shift=0):
    require(frames and len(frames) == len(rules), "Incomplete program")
    k = frames[0].k
    phase, word = frames[0].base, []
    for frame, f in zip(frames, rules, strict=True):
        require(frame.k == k and frame.base == phase, "Broken phase alignment")
        word.extend(days(k, frame.emit(f)))
        phase += frame.size-shift
    return tuple(word)


def answer(frames, row, i):
    """Read the state from a full panel. One known input needs only its own guard."""
    return value(row, frames[0].base+i)-frames[-1].base-frames[-1].size


def inspect_path(frames, selected, start=0, *, shift=0):
    """Reconstruct states using just the local action record and the initial phase."""
    require(frames and sum(f.size for f in frames) == len(selected), "Wrong action count")
    k = frames[0].k
    turn, first = divmod(start-frames[0].base, k)
    phase, t, path = start, 0, [first-shift]
    for frame in frames:
        require(phase == frame.base+shift+path[-1]+turn*k, "Lost alignment")
        for _ in range(frame.size):
            i = selected[t]
            stage = phase % k
            require(i is None or 2*i == stage, "Action at a different stage")
            phase += int(stage % 2 == 1 or i is not None)
            t += 1
        state = phase-frame.base-frame.size-turn*k
        require(0 <= state <= path[-1]+shift, "State outside rule bounds")
        path.append(state)
    return tuple(path)
