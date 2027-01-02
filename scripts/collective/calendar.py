"""Conditional timing and concrete execution of a Flow script.

The calendar bounds successful tests without expanding the stream.
Execution uses concrete inputs and an explicit credit assumption.
No host or peer progress follows from the program alone.
"""
from collections.abc import Mapping
from dataclasses import dataclass

from streaming_compile import integer
from streaming_transport import MAX_BITS

from .contacts import Every, Hold, Wait, _bits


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


def calendar(script, count, words):
    """All counts include the fetch and sampler costs. Assume no queue stalls."""
    integer(count, 0, MAX_BITS, "START count")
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
    return Calendar(words, count, tx, rx, tuple(questions), now.shifted(2))


@dataclass(frozen=True)
class Execution:
    """Exact pre-edge drive changes and successful raw contacts."""
    drives: tuple[tuple[int, str], ...]
    stalls: tuple[tuple[int, int], ...]  # (stream index, extra ticks)
    hits: tuple[int, ...]
    samples: tuple[int, ...]
    rx: str
    retained: int
    outcome: str  # completed, fault (explicit) or timeout

    def pins(self):
        """Include START acceptance and the first retained edge."""
        end = self.retained+1
        for i, (t, value) in enumerate(self.drives):
            stop = self.drives[i+1][0] if i+1 < len(self.drives) else end
            for _ in range(t, stop):
                yield value


def _payload(step, pattern, bit):
    """TX replaces one pad on both halves of a bit, after reservation."""
    i = step.send
    if i is None:
        return pattern
    high = (bit == "1") != step.invert
    level = ("-" if step.drain else "1") if high else "0"
    return pattern.ljust(i, "-")[:i] + level + pattern[i+1:]


def execute(script, count, raw, tx="", ready=None, before=""):
    """Interpret checked source directly. No instruction rows or queue model.

    ready[i] is the first pre-edge with both credits available for bit i.
    The default models ideal service. A missing input observation is an
    unknown, even when a finite poll budget would eventually expire.
    """
    integer(count, 0, MAX_BITS, "START count")
    beat = next(s for s in script.steps if isinstance(s, Every))
    if type(tx) is not str or set(tx)-set("01") or len(tx) != (count if beat.send is not None else 0):
        raise ValueError("Supply one chronological TX bit per transmission")
    if ready is None:
        ready = {}
    if not isinstance(ready, Mapping) or any(
            type(i) is not int or not 0 <= i < count or type(t) is not int or t < 0
            for i, t in ready.items()) or (ready and beat.sample is None and beat.send is None):
        raise ValueError("Use stream indices and nonnegative reservation times for TX or RX")

    drives, stalls, hits, samples, bits = [], [], [], [], []

    def drive(t, pins):
        pins = pins.rstrip("-")
        if not drives or drives[-1][1] != pins:
            drives.append((t, pins))

    def inputs(t):
        if t >= len(raw):
            raise ValueError(f"Need a raw observation at +{t}")
        integer(raw[t], 0, 3, "Raw inputs")
        return raw[t]

    def poll(t, pattern, within):
        if pattern is None:
            return t
        stop = None if within is None else t+within
        while stop is None or t < stop:
            if all(c == "-" or int(c) == inputs(t) >> i & 1 for i, c in enumerate(pattern)):
                hits.append(t)
                return t
            t += 1
        return None

    def end(t, outcome):
        drive(t, script.idle)
        return Execution(tuple(drives), tuple(stalls), tuple(hits), tuple(samples),
                         "".join(bits), t, outcome)

    now = 0
    _bits(before, 3)
    drive(0, before)
    drive(1, script.idle)
    for step in script.steps:
        if isinstance(step, Hold):
            drive(now+2, step.drive)
            if step.change:
                at, other = step.change
                drive(now+2+at, other)
                drive(now+step.ticks+1, step.drive)
            now += step.ticks
        elif isinstance(step, Wait):
            drive(now+2, step.drive)
            hit = poll(now, step.pattern, step.within)
            if hit is None:
                return end(now+step.within+2, "timeout")
            now = hit+2
        else:
            if count:
                last = step.last or step.drive
                drive(now+2, (last if count == 1 else step.drive)[0])
            for i in range(count):
                extra = ready.get(i, 0) - (now+2)
                if extra > 0:
                    stalls.append((i, extra))
                    now += extra
                lo, hi = last if i+1 == count else step.drive
                bit = tx[i] if tx else None
                drive(now+3, _payload(step, lo, bit))
                at = now+step.at
                drive(at+3-int(step.until is not None), _payload(step, hi, bit))
                hit = poll(at, step.until, step.within)
                if hit is None:
                    return end(at+step.within+2, "timeout")
                if step.sample is not None:
                    samples.append(hit)
                    bits.append(str(inputs(hit) >> step.sample & 1))
                now = hit+step.period-step.at
                drive(now+2, lo)
            now += 1  # fetch, including a skipped stream
    return end(now+2, "fault" if script.fault else "completed")
