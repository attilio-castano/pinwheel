"""Conditional timing of a Flow script, without enumerating its stream.

Windows bound *successful* tests. A stalled boundary shifts subsequent
edges. No host or peer progress follows from the program alone.
"""
from dataclasses import dataclass

from streaming_compile import integer
from streaming_transport import MAX_BITS

from .contacts import Every, Hold, Wait


@dataclass(frozen=True)
class Window:
    earliest: int
    latest: int | None

    def shifted(self, ticks, *, extra=0):
        end = None if self.latest is None or extra is None else self.latest + ticks + extra
        return Window(self.earliest + ticks, end)


@dataclass(frozen=True)
class Question:
    """Raw edges, from accepted START. Index into Script.steps with step."""
    step: int
    count: int
    first: Window
    last: Window
    first_fault: int | None  # earliest pre-edge showing timeout at this step


@dataclass(frozen=True)
class Calendar:
    words: int
    count: int
    tx_bits: int
    rx_bits: int
    questions: tuple[Question, ...]
    retained: Window  # first pre-edge after reaching the explicit terminal


def inspect(script, count):
    """All counts include the fetch and sampler costs. Assume no queue stalls."""
    integer(count, 0, MAX_BITS, "START count")
    image = script.compile()
    now = Window(0, 0)
    questions = []
    tx = rx = 0
    for i, step in enumerate(script.steps):
        if isinstance(step, Hold):
            now = now.shifted(step.ticks)
            continue
        if isinstance(step, Wait):
            times, period, at, pattern = 1, 0, 0, step.pattern
        else:
            times, period, at, pattern = count, step.period, step.at, step.until
            tx = count if step.send is not None else 0
            rx = count if step.sample is not None else 0
            if count == 0:  # A skipped stream still consumes its fetch.
                now = now.shifted(1)
                continue
        # A mask of zero is an unconditional poll. It cannot time out.
        guarded = bool(pattern and pattern.strip("-"))
        budget = step.within
        misses = (None if budget is None else budget-1) if guarded else 0
        total = None if misses is None else times*misses
        if guarded or isinstance(step, Every) and step.sample is not None:
            fault = now.earliest+at+budget+2 if guarded and budget is not None else None
            questions.append(Question(i, times, now.shifted(at, extra=misses),
                                      now.shifted(at+(times-1)*period, extra=total), fault))
        elapsed = 2 if isinstance(step, Wait) else 1+times*period
        now = now.shifted(elapsed, extra=total)
    return Calendar(len(image.words), count, tx, rx, tuple(questions), now.shifted(2))
