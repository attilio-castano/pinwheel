"""Encode several uses of one answer in a fixed sequence of pulse rows.

On each interval drive a constant mask with equal LOW and HIGH enables.
Changing a mask consumes a row. A row lasts 4..514 ticks, including
the final fetch. See Comparison.emitPulse. Only the lengths and wiring
are known at program construction time.
"""
from streaming_ready_compile import Cell, Instruction
from streaming_wire_cases import require

from .checks import natural

MAX_ROWS = 64-2  # stream and HALT


def segments(clock, offsets):
    """A pulse interval per pad, expressed as runs (mask, length).

    Return None for an unsupported split. This backend uses only rows
    with identical LOW and HIGH, and leaves drive_wait unused.
    """
    require(type(offsets) is tuple and 0 < len(offsets) <= 3 and
            all(natural(k) for k in offsets) and offsets[0] == 0, "Unexpected pad schedule")
    on = tuple(k*clock.step for k in offsets)
    edges = sorted({t+delta for t in on for delta in (0, clock.width)})
    result = []
    for a, b in zip(edges, edges[1:]):
        mask = sum(1 << i for i, t in enumerate(on) if t <= a < t+clock.width)
        duration = b-a
        rows = (duration+513)//514
        if duration < 4 or rows+len(result) > MAX_ROWS:
            return None
        for n in range(rows, 0, -1):
            part = min(514, duration-4*(n-1))
            result.append((mask, part))
            duration -= part
    return tuple(result)


def high(mask, delay, width):
    """One pulse row. Idle through the boundary, active only in HIGH."""
    return Instruction("pulse", Cell(low_cycles=delay-1, high_cycles=width, high_enabled=mask))


def pulse(mask, width):
    require(natural(mask) and mask < 8 and natural(width) and 4 <= width <= 514,
            "Unrepresentable pulse")
    high = min(width-3, 256)
    return Instruction("pulse", Cell(low_enabled=mask, high_enabled=mask,
                                     low_cycles=width-2-high, high_cycles=high))


def emit(clock, offsets, pad=0):
    require(natural(pad) and pad+len(offsets) <= 3, "Unavailable output pad")
    runs = segments(clock, offsets)
    require(runs is not None, "No pulse-only lowering for these send times")
    return tuple(pulse(mask << pad, ticks) for mask, ticks in runs)
