"""Distributed FIFO transfer with the least time for a fixed phase layout.

A provider keeps the first B+i-F(i) waits of reference trajectory i.
The all-retained reference realizes identity. The receiver only needs
its local copy of the public layout and the ordinary booking replies.
"""
from bisect import bisect_left
from dataclasses import dataclass
from functools import cached_property
from itertools import accumulate

from streaming_wire_cases import require
from . import catalan, holds


@dataclass(frozen=True)
class Frame:
    wheel: holds.Wheel
    h: int
    bound: int
    base: int

    def __post_init__(self):
        require(all(type(i) is int for i in (self.h, self.bound, self.base)) and
                1 <= self.bound < self.h <= self.wheel.k, "Invalid frame")
        require(self.h < self.wheel.k or len(self.wheel.waits) == self.h,
                "No gap and a forced position")

    @cached_property
    def first(self):
        turn, r = divmod(self.base, self.wheel.k)
        return turn*len(self.wheel.waits)+bisect_left(self.wheel.waits, r)

    def position(self, i, level):
        gap = self.wheel.k-self.h
        excess = max(0, self.h-len(self.wheel.waits))
        index = self.first+i+(level//gap*excess if gap else 0)
        return self.wheel.stop(index)

    @cached_property
    def end(self):
        return self.position(self.h-1, self.bound-1)-(self.h-1)

    @property
    def size(self):
        return self.bound+self.end-self.base

    @cached_property
    def tracks(self):
        def address(i, level):
            p = self.position(i, level)
            return p-self.base-i+level, p % self.wheel.k

        rows = tuple(tuple(address(i, l) for l in range(self.bound)) for i in range(self.h))
        used = {a for row in rows for a in row}
        require(len(used) == self.h*self.bound and
                all(0 <= t < self.size for t, _ in used), "Invalid trajectory layout")
        return rows

    def emit(self, f):
        require(catalan.ordered(f) and len(f) == self.h and
                all(i <= y <= i+self.bound for i, y in enumerate(f)), "Invalid arrival rule")
        dates = [set() for _ in range(self.size)]
        for i, y in enumerate(f):
            for t, phase in self.tracks[i][:self.bound+i-y]:
                dates[t].add(phase)
        return tuple(map(frozenset, dates))


def chain(k, h, bound, legs, start=0):
    require(type(k) is int and k % 2 and k > h and type(legs) is int and legs > 0,
            "Invalid chain")
    wheel = holds.Wheel(k, tuple(range(0, k, 2)))
    frames = []
    for _ in range(legs):
        frame = Frame(wheel, h, bound, start)
        frames.append(frame)
        start = frame.end
    return tuple(frames)


def compare(h, bound, legs, scale=4):
    """(data symbols, phases, dates), for every legal odd width at the chosen gap."""
    require(type(scale) is int and 2 <= scale <= 128, "Invalid timing")
    for k in range((h+1) | 1, 2+257//scale, 2):
        dates = sum(frame.size for frame in chain(k, h, bound, legs))
        yield dates*((k+1)//2), k, dates


@dataclass(frozen=True)
class Route:
    # horizon-1 denotes failure. minima are public lower bounds
    # on the duration of any finite connection for each leg.
    horizon: int
    minima: tuple[int, ...]
    bound: int
    k: int

    def __post_init__(self):
        require(type(self.horizon) is int and type(self.minima) is tuple and self.minima and
                all(type(v) is int and v >= 0 for v in self.minima) and
                type(self.bound) is int and 1 <= self.bound < self.h and
                type(self.k) is int and self.k > self.h and self.k % 2,
                "Invalid public timetable parameters")

    @property
    def h(self):
        return self.horizon-sum(self.minima)

    @property
    def legs(self):
        return len(self.minima)

    @cached_property
    def offset(self):
        return tuple(accumulate(self.minima, initial=0))

    @cached_property
    def frames(self):
        return chain(self.k, self.h, self.bound, self.legs)

    @property
    def origin(self):
        return self.frames[-1].end

    def normalize(self, j, f):
        require(catalan.ordered(f) and len(f) == self.horizon and
                all(y == self.horizon-1 or i+self.minima[j] <= y for i, y in enumerate(f)),
                "Invalid public minimum or arrival profile")
        return tuple(min(self.h-1, f[self.offset[j]+i]-self.offset[j+1]) for i in range(self.h))

    def send(self, profiles):
        require(len(profiles) == self.legs, "Missing leg")
        word = []
        for j, (frame, f) in enumerate(zip(self.frames, profiles, strict=True)):
            word.extend(holds.days(self.k, frame.emit(self.normalize(j, f))))
        return tuple(word)

    def project(self, j, time):
        """Disclose failure as soon as the remaining minima preclude the deadline."""
        return time if time-self.offset[j] < self.h-1 else self.horizon-1

    def decode(self, progress):
        label = progress-self.origin
        require(0 <= label < self.h, "Progress outside the final interval")
        return self.offset[-1]+label

    def read(self, selected, start=0):
        require(len(selected) == sum(f.size for f in self.frames) and 0 <= start < self.h,
                "Wrong action count or initial level")
        step = start
        pos, path = 0, [self.project(0, start)]
        for j, frame in enumerate(self.frames):
            original = step-frame.base
            for action in selected[pos:pos+frame.size]:
                phase = step % self.k
                require(action is None or phase == 2*action, "Invalid checkpoint")
                step += int(phase % 2 or action is not None)
            pos += frame.size
            level = step-frame.end
            require(original <= level < self.h and level <= original+self.bound, "Invalid progress")
            path.append(self.project(j+1, self.offset[j+1]+level))
        return tuple(path)
