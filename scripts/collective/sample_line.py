"""One shared TX sink line. Timestamps are measured relative to the nominal end."""
from dataclasses import dataclass

from streaming_wire_cases import require

from .counting import width
from .overlap import events


def drive(word, lag, ticks):
    """Active-low enable, initially released and finally driven."""
    return (bytes(lag)+b"".join(b"\1\1\1\0" if b == "1" else bytes(4) for b in word)
            + b"\1"*(ticks-lag-4*len(word)))


@dataclass(frozen=True)
class Prediction:
    low: bytes
    hits: tuple
    origin: int
    relative: tuple


def predict(words, lags, strides, budgets, drain):
    """All raw samples, without using masks, price tables or calendar unions."""
    require(len(words) == len(lags) and len(strides) == len(budgets) > 0 and
            min(strides) >= 4 and min(budgets) >= 1, "Mismatched schedule")
    require(all(t in (0, 1, 2) for t in lags), "Only use two ticks for controls")
    origin = 4*width(words)
    ticks = origin+drain+4
    line = 0
    for word, lag in zip(words, lags, strict=True):
        line |= int.from_bytes(drive(word, lag, ticks), "little")
    low = line.to_bytes(ticks, "little")
    hits = tuple(events(low, 1, step, k) for step, k in zip(strides, budgets, strict=True))
    relative = tuple(h[-1]+s-origin for h, s in zip(hits, strides, strict=True))
    return Prediction(low, hits, origin, relative)
