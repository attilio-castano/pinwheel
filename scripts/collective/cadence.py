"""The fast observer clocks a one-bit vote of many repair budgets.

Every index here starts at the nominal first slot, before the first edge.
"""
from dataclasses import dataclass

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from . import sample_line
from .repair import loss
from .stages import resolve


@dataclass(frozen=True)
class Meter:
    k: int
    credits: int
    low: int

    @property
    def stride(self):
        return 4*self.k

    @property
    def high(self):
        return self.stride-2-self.low

    def wake(self, event):
        return event+self.stride+1-self.low

    def enables(self, length, events):
        require(len(events) == self.credits, "Missing matches")
        pins = bytearray([1])*length
        for t in events[:-1]:
            x = self.wake(t)
            pins[x:t+self.stride+2] = bytes(self.low+1)
        end = self.wake(events[-1])
        require(0 <= end < length-1, "Short readout")
        pins[end] = 0
        pins[end+1:] = bytes([2])*(length-end-1)
        return pins


def biased(n, k, b):
    """Set the LOW duty to place the final fetch two ticks beyond the threshold."""
    require(all(type(x) is int for x in (k, n, b)) and 1 <= n <= MAX_BITS and
            2 <= k <= 64 and 0 <= b < n, "Invalid period or allowance")
    extra = (-(n+b)) % k
    require(extra != 0, "Unrepresentable LOW at this reference")
    meter = Meter(k, (n+b+extra)//k, 4*extra-1)
    require(1 <= meter.low <= 256 and 1 <= meter.high <= 256 and
            1 <= meter.credits <= MAX_BITS, "Meter does not fit")
    return meter


@dataclass(frozen=True)
class Observation:
    meters: tuple
    losses: tuple
    capacity: int
    raw: sample_line.Prediction
    at: int
    stops: tuple
    expected: bool
    bit: bool
    deadline: int


def read(rows, lags, n, tests, delays, *, wrong=False):
    w = resolve(rows)
    require(0 < len(w) <= n <= MAX_BITS and tests and len(delays) == len(tests)+1,
            "Invalid readout")
    require(0 <= min(delays) and max(delays) <= (3 if wrong else 1) and max(lags) <= 1,
            "Delay outside test")
    meters = (Meter(1, n, 1), *(biased(n, k, b) for k, b in tests))
    require(w.endswith("0"*max(m.k for m in meters)), "Missing common tail")
    deadline = 4*(n+len(w)+max(b for _, b in tests))+12
    raw = sample_line.predict(rows, lags, tuple(m.stride for m in meters),
                              tuple(m.credits for m in meters), deadline-4*len(w)-4)
    stops = tuple(m.wake(e[-1]) for m, e in zip(meters, raw.hits, strict=True))
    c = w.count("0")
    losses = tuple(loss(w, k) for k, _ in tests)
    expected = all(l <= b for l, (_, b) in zip(losses, tests, strict=True))
    x = 4*(n+c)+min(lags)
    ys = tuple(x+4*(b-l)+2 for l, (_, b) in zip(losses, tests, strict=True))
    require(stops == (x, *ys), "Biased stop mismatch")
    # At raw t the terminal marker is high through the fetch edge.
    at = stops[0]+1+delays[0]
    bit = all(at <= y+j for y, j in zip(stops[1:], delays[1:], strict=True))
    require((bit != expected) == wrong and max(*stops, at+4) < deadline, "Unexpected vote")
    return Observation(meters, losses, c, raw, at, stops, expected, bit, deadline)
