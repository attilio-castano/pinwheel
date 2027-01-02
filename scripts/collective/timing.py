"""Sampled timing models for the two-wire observer. No host or chip internals."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Match:
    answer: int
    raw_time: int
    done: int
    seen: tuple


def observe(changes, armed, period, phase, k):
    """Predict guard results from pre-edge raw levels on a quiet, armed bus.

    Changes use half-open intervals in global time. The observer samples at
    phase + i*period. After the last change we extend the terminal idle.
    The observation interval begins with the observer already polling.
    """
    if not (period > 0 and k > 0 and changes and changes[-1][1] == 2):
        raise ValueError("Expected a positive period, a positive count and eventual idle")
    idx = 0
    cursor = armed + (phase - armed) % period

    def wait(mask, target):
        nonlocal idx, cursor
        while True:
            while idx + 1 < len(changes) and changes[idx + 1][0] <= cursor:
                idx += 1
            time, raw = changes[idx]
            value = raw if time <= cursor else 0
            if value & mask == target:
                return cursor, value
            cursor += period

    seen = []
    for i in range(k - 1):
        hit, _ = wait(2, 2)
        cursor = hit + 2 * period
        low, _ = wait(1, 0)
        seen.append((hit, low))
        # The stream has an extra boundary and low phase before it polls.
        cursor = low + (4 if i == k - 2 else 2) * period
    hit, raw = wait(2, 2)
    # Two sampler stages, one high clock and one terminal fetch.
    return Match(raw & 1, hit, hit + 4 * period, tuple(seen))


def regular(bits, high, gap):
    """Synchronous emitters, no stalls. The last boundary lasts one tick."""
    result = []
    for i, bit in enumerate(bits):
        start = i * (high + gap)
        result.extend(((start, 1 | int(bit) << 1), (start + high, 0)))
    result.append((result[-1][0] + 1, 2))
    return result


def safe(high, gap, period, k):
    """Phase-independent boundary for regular slots, k consecutive hits or more."""
    if min(high, gap, period, k) < 1:
        raise ValueError("All durations and the threshold must be positive")
    return period <= high and (k == 1 or
                               (period <= gap and max(high, 2 * period) + 5 * period <= 2 * high + gap))
