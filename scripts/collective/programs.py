"""Compile the collective examples with the unchanged sampled-ready assembler."""

from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_wire_cases import require

HALT = Instruction("halt")
GO = Guard(2, 0)  # a falling edge after arming with the second input high
RELEASED = Guard(1, 1)
BASE = 14
STEP = 8


def bits(text):
    require(text and set(text) <= {"0", "1"}, "Expected a nonempty binary string")
    return tuple(c == "1" for c in text)


def binary(values):
    return "".join("1" if v else "0" for v in values)


def intersection_image(ticks=4):
    """Share a ready line on bit 0 and a data line on bit 1. Idle holds ready low."""
    cell = Cell(low_cycles=ticks, high_cycles=ticks, low_enabled=1,
                tx_output=1, rx_input=1, transmit=True, receive=True, tx_enable_mode=True)
    return lower([Instruction("stream", cell, RELEASED), HALT], idle_enabled=1)


def offer_image(low=4, high=4, *, label=False):
    """Output 0 is ready. Tie output 1 (TX) and output 2 (ready copy) to event.

    At a boundary both lines are low. While high, event means every
    transmitter offers this slot. A label sender puts output 1 on a
    separate line instead and holds that data line low at the end.
    """
    cell = Cell(low_cycles=low, high_cycles=high, low_enabled=7, high_enabled=2,
                tx_output=1, transmit=True, tx_enable_mode=True)
    return lower([Instruction("stream", cell, RELEASED), HALT], idle_enabled=3 if label else 1)


def observe_image(k=1):
    """Capture ready on event k. Idle satisfies both waits, repeatedly."""
    require(type(k) is int and 1 <= k <= 32, "A 64-word observer can count 1..32")
    count = Instruction("drive_wait", pins=Pins(), guard=Guard(2, 2))
    separate = Instruction("drive_wait", pins=Pins(), guard=Guard(1, 0))
    cell = Cell(receive=True, rx_input=0)
    return lower([count, separate] * (k - 1) + [Instruction("stream", cell, Guard(2, 2)), HALT])


def counter_image(low=5):
    """Count events with START. Hold output 0 low until the kth guarded cell ends."""
    cell = Cell(low_cycles=low, high_cycles=1, low_enabled=1, high_enabled=1)
    return lower([Instruction("stream", cell, Guard(2, 2)), HALT])


def subset_code(rank, size=11, weight=4):
    """Lexicographic unranking of fixed-size subsets, earliest positions first."""
    from math import comb
    require(type(size) is int and type(weight) is int and 0 <= weight <= size and size > 0,
            "Invalid subset dimensions")
    require(type(rank) is int and 0 <= rank < comb(size, weight), "No subset of this rank")
    result = []
    for n in range(size, 0, -1):
        take = comb(n - 1, weight - 1) if weight else 0
        if rank < take:
            result.append("1")
            weight -= 1
        else:
            result.append("0")
            rank -= take
    return "".join(result)


def marker_image(width):
    """Return from a low pulse to the passive high level after exactly width clocks."""
    pulse = Cell(low_cycles=width - 6, high_cycles=4, low_enabled=2, high_enabled=2)
    return lower([Instruction("pulse", pulse), Instruction("stream", Cell()), HALT])


def timed_image(delays):
    """Arm. For each digit, pull low then wait for everyone's release. Sample the marker."""
    rows = [Instruction("drive_wait", pins=Pins(enabled=1), guard=GO)]
    for digit in delays:
        require(type(digit) is int and 0 <= digit <= 31, "Delay digit must be in 0..31")
        rows.append(Instruction("pulse", Cell(low_cycles=4 + STEP * digit, high_cycles=4,
                                              low_enabled=1, high_enabled=1)))
        rows.append(Instruction("drive_wait", pins=Pins(), guard=RELEASED))
    require(len(rows) > 1, "Expected at least one synchronization")
    capture = Cell(low_cycles=4, high_cycles=4, rx_input=1, receive=True)
    return lower([*rows, Instruction("stream", capture), HALT])


def threshold(rounds, total):
    """Classify sums >= total. Raw marker observation is six clocks after final rise."""
    return BASE * rounds + STEP * total + 6 - STEP // 2


def complementary(text):
    return tuple(t for b in bits(text) for t in (int(b), int(not b)))


def alice(row, size):
    require(0 <= row < size, "Missing row")
    return tuple(int(j != row) for j in range(size))


def bob(column):
    return tuple(int(flag) for flag in column)


def composition(index, length=5, weight=7):
    """Unrank a weak composition in lexicographic order without a lookup table."""
    from math import comb
    require(type(weight) is int and weight >= 0 and type(length) is int and length >= 1,
            "Invalid shape")
    require(type(index) is int and 0 <= index < comb(weight + length - 1, length - 1),
            "Too many values for this shape")
    result = []
    for remaining in range(length - 1, 0, -1):
        for part in range(weight + 1):
            count = comb(weight - part + remaining - 1, remaining - 1)
            if index < count:
                result.append(part)
                weight -= part
                break
            index -= count
    return (*result, weight)


def compare_source(low=2, high=5, mode="strobed"):
    """The two senders run the SAME words. Only the connection of TX differs."""
    require(mode in ("strobed", "eq", "lt", "le"), "Unknown comparison")
    arm = Instruction("drive_wait", pins=Pins(enabled=7), guard=Guard(1, 0))
    gap = {"strobed": 7, "eq": 1, "lt": 0, "le": 0}[mode]
    cell = Cell(low_cycles=low, high_cycles=high, low_enabled=gap, high_enabled=1,
                tx_output=0, transmit=True, tx_enable_mode=True)
    # Emit (X,Y) = (0,1) then release X if equality should pass. Finally
    # offer (1,0), so the other detector finishes even on equality.
    ask = Cell(low_cycles=1, high_cycles=6, low_enabled=2, high_enabled=2 if mode == "lt" else 0)
    close = Cell(low_cycles=1, high_cycles=3, low_enabled=4, high_enabled=4)
    return lower([arm, Instruction("stream", cell), Instruction("pulse", ask),
                  Instruction("pulse", close), HALT], idle_enabled=7)


def compare_latch():
    """A (1,0) slot leads to a persistent low on X after HALT."""
    return lower([Instruction("stream", Cell(), Guard(3, 1)), HALT], idle_enabled=1)


def compare_reader():
    """Start the senders, wait for (0,1), then read X three clocks later."""
    start = Instruction("drive_wait", pins=Pins(enabled=1), guard=Guard(3, 2))
    return lower([start, Instruction("stream", Cell(receive=True)), HALT])
