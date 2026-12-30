"""Find a maximum schedule on a single high-matching Pinwheel guard.

A row is a list of dates. Each date is a string of permissions in
checkpoint order. Bits go onto X in reverse order within each date.
One idle date is mandatory between successive checkpoints of a job.
The next job may begin on the date immediately after completion.
"""
from dataclasses import dataclass

from streaming_transport import MAX_BITS
from streaming_wire_cases import require


def shape(row):
    require(row and len(row[0]) >= 2, "Need dates with at least two checkpoints")
    m = len(row[0])
    require(all(isinstance(d, str) and len(d) == m and set(d) <= {"0", "1"} for d in row),
            "Expected equal-width binary dates")
    return len(row), m


def approvals(rows):
    """Reference only. A participant compiles its own row without this."""
    require(rows and len({shape(row) for row in rows}) == 1, "Need matching calendars")
    return tuple("".join("1" if all(x == "1" for x in flags) else "0"
                         for flags in zip(*day, strict=True)) for day in zip(*rows, strict=True))


def advance(progress, day):
    """Earliest possible checkpoint. Odd stages are mandatory waits."""
    stage = progress % (2*len(day)-1)
    if stage % 2:
        return progress+1, None
    if day[stage//2] == "1":
        return progress+1, stage//2
    return progress, None


def first(days, start=0):
    shape(days)
    actions = []
    for day in days:
        start, i = advance(start, day)
        actions.append(i)
    return start, tuple(actions)


def optimum(days):
    """Dynamic program permitting all skips. Keep the best count per stage."""
    _, m = shape(days)
    width = 2*m-1
    states = {0: 0}
    for day in days:
        next_states = {}
        for q, score in states.items():
            if q % 2 or day[q//2] == "1":
                after = (q+1) % width
                next_states[after] = max(next_states.get(after, 0), score+int(after == 0))
            if q % 2 == 0:
                next_states[q] = max(next_states.get(q, 0), score)
        states = next_states
    return max(v*width+k for k, v in states.items())


def bookings(actions, m):
    """Return completed jobs as dates and keep a possible provisional suffix separate."""
    finished, pending = [], []
    for date, position in enumerate(actions):
        if position is None:
            continue
        require(position == len(pending) and (not pending or date >= pending[-1]+2),
                "Out-of-order checkpoints or too little spacing")
        pending.append(date)
        if len(pending) == m:
            finished.append(tuple(pending))
            pending = []
    return tuple(finished), tuple(pending)


@dataclass(frozen=True)
class Plan:
    m: int
    scale: int = 4

    def __post_init__(self):
        require(type(self.m) is type(self.scale) is int and self.m >= 2 and self.scale >= 2,
                "Invalid scheduler parameters")
        require(self.high <= 256 and self.symbol <= 256, "Cell duration outside the chip")

    @property
    def stages(self):
        return 2*self.m-1

    @property
    def stride(self):
        return self.stages*self.scale

    @property
    def low(self):
        return self.scale-1

    @property
    def high(self):
        return self.stride-self.scale-1

    @property
    def symbol(self):
        return 2*self.scale

    @property
    def date(self):
        return self.m*self.symbol

    def length(self, n, collect=True):
        return 1 + self.m*(n+int(collect))

    def budget(self, n):
        return 2+n+n//self.stages

    def tx(self, row, collect=True):
        n, m = shape(row)
        require(m == self.m and max(self.length(n, collect), self.budget(n)) <= MAX_BITS,
                "Wrong shape or too many dates")
        return "0"+"".join(d[::-1] for d in row)+("1"*m if collect else "")

    def latest(self, n):
        return self.stride*(2+n//self.stages)-self.scale+1

    def delay(self, n, progress):
        require(0 <= progress <= n, "Unattainable progress")
        return self.latest(n)-self.scale*progress

    def read(self, n, origin, stop, radius=0, lateness=0):
        """Independent timestamp errors and a one-sided launch or data delay."""
        require(all(type(v) is int for v in (origin, stop, radius, lateness)) and
                min(lateness, radius) >= 0 and lateness+4*radius < self.scale,
                "Insufficient timestamp spacing")
        offset = self.latest(n)-(stop-origin)
        progress = (offset+lateness+2*radius)//self.scale
        error = (stop-origin)-self.delay(n, progress)
        require(-2*radius <= error <= lateness+2*radius, "Inconsistent completion time")
        return progress

    def selected(self, n, rx):
        """Ignore the launch bit and the date without a predecessor."""
        require(len(rx) == self.length(n) and set(rx) <= {"0", "1"}, "Wrong RX shape")
        actions = []
        for i in range(n):
            base = 1+(i+1)*self.m
            part = rx[base:base+self.m][::-1]
            require(part.count("1") <= 1, "Multiple selections in a date")
            actions.append(part.index("1") if "1" in part else None)
        return tuple(actions)

    def cross_check(self, n, rx, progress):
        """Compare the decisions with BUSY. No sender calendars are needed."""
        actions = self.selected(n, rx)
        jobs, pending = bookings(actions, self.m)
        stage = 2*len(pending) - int(bool(pending) and pending[-1] == n-1)
        require(len(jobs)*self.stages + stage == progress, "RX and BUSY disagree")
        return jobs, pending

    def trace(self, days, *, load_delta=0):
        """Schedule actual test times independently of the stage machine.

        Time zero starts the first date. The one guaranteed launch
        match is at -1. Leave X high after the last date.
        """
        n, m = shape(days)
        require(m == self.m, "Wrong checkpoint width")
        x = bytearray()
        for day in days:
            for b in day[::-1]:
                x.extend([int(b)]*(self.symbol-1))
                x.append(1)
        end = len(x)
        hits = [-1]
        needed = self.budget(n)+load_delta
        require(needed >= 2, "Not enough hit credit")
        while len(hits) < needed:
            t = hits[-1]+self.stride
            while t < end and not x[t]:
                t += 1
            hits.append(t)
        release = self.high+3
        stop = hits[-1]+release
        output = bytearray(max(stop, end+self.date)+2)
        for t in hits[:-1]:
            output[t+release:t+release+self.scale] = bytes([1])*self.scale
        output[stop:] = bytes([1])*(len(output)-stop)
        return x, hits, output, stop
