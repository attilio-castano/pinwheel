"""Earliest arrival across a row of legs with privately supplied offers.

A leg may switch providers. Waiting before boarding is allowed.
Each table is FIFO after taking the earliest arrival over usable offers.
The greatest time label is reserved for unreachable.
"""
from dataclasses import dataclass
from functools import cached_property

from streaming_wire_cases import require
from . import catalan


def profile(h, departures):
    """List of (departure, arrival) pairs to earliest possible arrival by ready time."""
    departures = tuple(departures)
    require(type(h) is int and h >= 2 and
            all(type(t) is int and type(y) is int and 0 <= t <= y < h-1 for t, y in departures),
            "Invalid timetable")
    best = [h-1]*h
    for t, y in departures:
        best[t] = min(best[t], y)
    for i in range(h-2, -1, -1):
        best[i] = min(best[i], best[i+1])
    return tuple(best)


def earliest(h, timetables, start=0):
    """Independent oracle. Keep all reachable arrival times from individual offers."""
    reachable = {start}
    trace = [start]
    for group in zip(*timetables, strict=True):
        reachable = {y for provider in group for t, y in provider
                     if any(i <= t for i in reachable)}
        trace.append(min(reachable, default=h-1))
    return tuple(trace)


@dataclass(frozen=True)
class Route:
    h: int
    bound: int
    legs: int

    def __post_init__(self):
        require(all(type(i) is int for i in (self.h, self.bound, self.legs)) and
                1 <= self.bound < self.h and self.legs >= 1, "Invalid route")

    @property
    def k(self):
        return (self.h+self.bound) | 1

    @cached_property
    def frames(self):
        base, frames = -self.bound, []
        for _ in range(self.legs):
            # All the centered intervals must have enough waits. A
            # wait at the center alone can still fail for radius one.
            n = self.k-1 if base % self.k in (0, 1) else self.k
            frames.append(catalan.book_frame(self.k, base, n))
            base += n-self.bound
        return tuple(frames)

    @property
    def origin(self):
        return self.frames[-1].base+self.frames[-1].size

    def extend(self, f):
        b, h = self.bound, self.h
        require(catalan.ordered(f) and len(f) == h and
                all(i <= y <= i+b for i, y in enumerate(f)), "Unrepresentable profile")
        return (0,)*b+f+(h-1,)*(self.k-b-h)

    def send(self, profiles):
        """Only the caller's own profiles and public parameters."""
        return catalan.encode(self.frames, tuple(map(self.extend, profiles)), shift=self.bound)

    def decode(self, progress):
        t = progress-self.origin
        require(0 <= t < self.h, "Invalid arrival")
        return t

    def read(self, selected):
        path = catalan.inspect_path(self.frames, selected, shift=self.bound)
        require(all(t <= y < self.h for t, y in zip(path, path[1:])), "Arrival out of order")
        return path

    def matching(self, profiles, path):
        """Local check and matching legs. An impossible connection has no provider."""
        require(len(profiles) == self.legs and len(path) == self.legs+1, "Missing leg")
        matches = []
        for j, f in enumerate(profiles):
            offered = f[path[j]]
            require(path[j+1] <= offered, "Missed a strictly better local offer")
            if path[j+1] == offered < self.h-1:
                matches.append(j)
        return tuple(matches)
