"""One device per bitmap. A low in the high phase acknowledges its own data.

Times use the pre-edge pins, with 0 the start of the START packet.
BUSY is a post-edge output. Only its last falling edge enters the answer.
"""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_wire_cases import require

from .programs import HALT

BEGIN = 337
BOOT = 1+3*245


def width(rows):
    k = len(rows[0]) if rows else 0
    require(1 <= k <= 65535 and all(len(x) == k and set(x) <= set("01") for x in rows),
            "Expected nonempty bitmaps of equal size")
    return k


def common(rows):
    return sum("0" not in x for x in zip(*rows, strict=True))


def image(low=1, *, barrier=False):
    return lower([Instruction("stream", Cell(low_cycles=low, high_enabled=2,
                  transmit=True, tx_enable_mode=True), Guard(1, 0)), HALT],
                 idle_enabled=int(barrier))


def gap(low):
    """No TX bit in the boundary clock. The shortest low needs one extra test."""
    return max(low+3, 5), 1 if low == 1 else 2


def decode(stop, k, low=1):
    cost, step = gap(low)
    result, extra = divmod(stop-BEGIN-cost*k, step)
    require(not extra and 0 <= result <= k, "Impossible duration")
    return result


def deadline(k, low):
    return BEGIN+(low+5)*k+1


def release(k):
    """Respect both BUSY and the minimum time for the host packets."""
    return max(245+248*((k+63)//64), deadline(k, 1))


@dataclass(frozen=True)
class Paths:
    """An empty delay matrix means every device sees one identical line."""
    low: int = 1
    phases: tuple[int, ...] = ()
    delays: tuple[tuple[int, ...], ...] = ()

    def starts(self, n):
        phases = self.phases or (0,)*n
        require(len(phases) == n and min(phases) == 0 and max(phases) <= 4, "Start phases")
        return phases

    def inputs(self, n):
        delays = self.delays or ((0,)*n,)*n
        require(len(delays) == n and all(len(row) == n and min(row) >= 0 and max(row) <= 16
                for row in delays), "Nonnegative path lengths required")
        return delays

    def check(self, rows):
        k, r = width(rows), len(rows)
        phases = self.starts(r)
        delays = self.inputs(r)
        if self.low == 1:
            require(max(phases) <= 2 and (not any(phases) or all(x[0] == "1" for x in rows))
                    and not any(map(any, delays)), "Needs aligned data and immediate feedback")
        else:
            require(not any(phases) and all(min(row) == 0 and max(row) <= self.low-2
                    for row in delays), "Outside the sampling envelope")
        require(k <= 64 or self == Paths(), "Long streams use the shortest common path")


@dataclass
class Wave:
    drives: list[bytearray]
    raw: list[bytearray]
    stopped: list[int]


def ticks(rows, paths=Paths()):
    """Schedule the next reservation only after observing a real resolved low."""
    k, r = width(rows), len(rows)
    low, phases, delays = paths.low, paths.starts(r), paths.inputs(r)
    n = deadline(k, low)+max(phases)+max(map(max, delays))*k+8
    drive = [bytearray(n) for _ in rows]
    raw = [bytearray([3])*n for _ in rows]
    index, boundary = [0]*r, [BEGIN+d for d in phases]
    for t in range(BEGIN, n):
        for i, b in enumerate(boundary):
            if t > b and index[i] < k:
                drive[i][t] = int(rows[i][index[i]] == "0") + 2*int(t > b+low)
        if not paths.delays:
            line = 2 if any(a[t] for a in drive) else 3
        for i, b in enumerate(boundary):
            if paths.delays:
                line = 2 if any(a[t-d] for a, d in zip(drive, delays[i], strict=True)) else 3
            raw[i][t] = line
            if t >= b+low-1 and line == 2 and index[i] < k:
                x = int(rows[i][index[i]] == "0")
                for j in range(t+1, t+4):
                    drive[i][j] = x + 2*int(j > b+low)
                boundary[i] = t+4
                index[i] += 1
    require(index == [k]*r and max(boundary) < n-1, "Missing terminal response")
    return Wave(drive, raw, boundary)


def predict(rows, paths=Paths()):
    paths.check(rows)
    w = ticks(rows, paths)
    k = width(rows)
    expect = common(rows)
    if paths == Paths():
        # In particular, every slot has a run of four low clocks.
        line = bytes().join(bytes([3])*(2 if "0" not in col else 1)+bytes([2])*4
                             for col in zip(*rows, strict=True))
    for i, stop in enumerate(w.stopped):
        require(decode(stop, k, paths.low) == expect, "Duration gives the wrong count")
        if paths == Paths():
            require(w.raw[i][BEGIN:stop] == line and w.raw[i][stop] == 3,
                    "Malformed acknowledgment")
    return w


def fixed(k):
    """A fixed script with two 32-bit FIFO entries. Truncate at the last chunk."""
    require(1 <= k <= 288, "Only 288 positions fit this open-loop schedule")
    rows = [(245, 64), (493, 64), (741, 32), (1016, 64), (1264, 32), (1512, 32)]
    return [(t, m) for j, (t, m) in enumerate(rows) if sum(n for _, n in rows[:j]) < k]


def follow(k, raw):
    """Refill 42 positions ahead, once the previous request is complete.

    At the observed rise 22 of the previous frame's positions are over.
    The second FIFO pop is at most 60 clocks away, well before admission.
    """
    posts = [(245, 64)]
    phase = 42
    for t in range(BEGIN+1, len(raw)):
        if 64*len(posts) >= k:
            break
        if raw[t-1] == 2 and raw[t] == 3:
            phase = (phase+1) % 64
            if phase == 0:
                posts.append((max(493, t+1), 64))
    require(64*len(posts) >= k, "Missing refill edges")
    return posts


def fixed_search(sent=0, available=245):
    """Enumerate maximal fixed schedules. Each last partial frame can be padded."""
    yield sent, ()
    for m in (32, 64):
        last = sent+m-96
        # That 32-bit chunk must already have left the FIFO at admission.
        earliest = max(available, BEGIN+6*last+1-90 if last >= 0 else 0)
        if earliest+92 <= BEGIN+5*sent:
            for n, rows in fixed_search(sent+m, earliest+248):
                yield n, ((earliest, m),)+rows
