"""Flow on one Pinwheel. Times count raw edges from accepted START.

Hold fixes the elapsed time. Wait advances on a raw match. Every repeats
a timed question (possibly guarded), with optional bit streams. Assemble
a Script from ordinary Python values, then bind the count at START.
Pin strings run left to right from pin 0. '-' leaves a pin alone (released
on output, ignored on input). Missing trailing pins have the same meaning.
"""
from dataclasses import KW_ONLY, dataclass

from streaming_compile import integer
from streaming_ready_compile import Cell, Guard, Instruction, Pins, WaitLimit, lower


def _bits(text, width):
    if type(text) is not str or len(text) > width or set(text) - set("01-"):
        raise ValueError(f"Expected up to {width} pins, each 0, 1 or -")
    high = sum(1 << i for i, c in enumerate(text) if c == "1")
    mask = sum(1 << i for i, c in enumerate(text) if c != "-")
    return high, mask


def sinks(mask):
    """Open-drain drive for a computed set of outputs."""
    integer(mask, 0, 7, "Output mask")
    return "".join("0" if mask >> i & 1 else "-" for i in range(3)).rstrip("-")


def _pair(drive):
    if type(drive) is not tuple or len(drive) != 2:
        raise ValueError("Provide two output patterns")
    return (*_bits(drive[0], 3), *_bits(drive[1], 3))


def _guard(pattern, within):
    value, mask = _bits(pattern, 2)
    return Guard(mask, value, WaitLimit(within))


def widths(ticks):
    """Fewest constant rows. Leave at least four ticks for the last."""
    integer(ticks, 4, 514*62, "Hold duration")
    for left in range((ticks+513)//514-1, -1, -1):
        part = min(514, ticks-4*left)
        yield part
        ticks -= part


@dataclass(frozen=True)
class Hold:
    """Drive for ticks. Optionally change after k visible ticks, returning
    to the initial drive for the final tick. No sampling or queue traffic.
    """
    ticks: int
    drive: str = ""
    _: KW_ONLY
    change: tuple[int, str] | None = None

    def rows(self):
        first = _bits(self.drive, 3)
        if self.change is None:
            for n in widths(self.ticks):
                second = min(n-3, 256)
                yield Instruction("pulse", Cell(n-2-second, second, *first, *first))
        else:
            integer(self.ticks, 4, 514, "Two-phase duration")
            if type(self.change) is not tuple or len(self.change) != 2:
                raise ValueError("Change needs an offset and a drive")
            after, drive = self.change
            integer(after, 2, 257, "First span")
            integer(self.ticks-after-1, 1, 256, "Second span")
            yield Instruction("pulse", Cell(after-1, self.ticks-after-1, *first, *_bits(drive, 3)))


def pulse(after, ticks, drive="0"):
    """One excursion from release, then a final tick of release."""
    integer(after, 2, 257, "Pulse offset")
    integer(ticks, 1, 256, "Pulse width")
    return Hold(after+ticks+1, change=(after, drive))


@dataclass(frozen=True)
class Wait:
    """Poll from raw tick zero. A match on tick m advances time by m+2.

    The new drive first appears at pre-edge +2. The first two tests
    therefore see the input before this drive can have affected it.
    """
    pattern: str
    _: KW_ONLY
    drive: str = ""
    within: int | None = None

    def rows(self):
        yield Instruction("drive_wait", pins=Pins(*_bits(self.drive, 3)),
                          guard=_guard(self.pattern, self.within))


@dataclass(frozen=True)
class Every:
    """Repeat at the minimum period. The first raw sample is at 'at'.

    A guard starts polling there. Each miss or queue stall delays the
    rest of the program by a tick. The winning raw edge supplies RX.
    The first drive begins at pre-edge +2. The second starts at at+3,
    or at+2 with a guard, absent stalls. A guarded period includes one
    test. An empty pattern always matches but still costs that test.
    """
    period: int
    _: KW_ONLY
    at: int
    drive: tuple[str, str] = ("", "")
    sample: int | None = None
    send: int | None = None
    drain: bool = False
    invert: bool = False
    until: str | None = None
    within: int | None = None
    last: tuple[str, str] | None = None

    def rows(self):
        guard = None if self.until is None else _guard(self.until, self.within)
        if guard is None and self.within is not None:
            raise ValueError("A poll budget needs a guard")
        if self.send is None and (self.drain or self.invert):
            raise ValueError("Only TX can use drain or invert")
        integer(self.at, 1, 257, "First sample")
        integer(self.period, 3, 514, "Period")
        base = _pair(self.drive)
        final = base if self.last is None else _pair(self.last)
        if any(a & ~b for a, b in zip(base, final)):
            raise ValueError("The last drive can only add enables or raise levels")
        l, e, h, f = (a ^ b for a, b in zip(base, final))
        cell = Cell(self.at-int(guard is not None), self.period-self.at-1, *base,
                    tx_output=0 if self.send is None else self.send,
                    rx_input=0 if self.sample is None else self.sample,
                    transmit=self.send is not None, receive=self.sample is not None,
                    tx_invert=self.invert, tx_enable_mode=self.drain,
                    last_low_levels=l, last_high_levels=h,
                    last_low_enabled=e, last_high_enabled=f)
        yield Instruction("stream", cell, guard)


def _delay(ticks):
    """Shortest input-independent prefix with released outputs."""
    integer(ticks, 0, 62*514, "Initial delay")
    if ticks == 0:
        return ()
    if ticks == 2:
        return (Wait(""),)  # Zero mask. The first test always succeeds.
    if ticks < 4:
        raise ValueError("A fixed prefix cannot spend one or three ticks")
    return (Hold(ticks),)


def place(tick, step):
    """Align a Wait or the first test of an Every to a local raw tick.

    Expand with *place(...). A two-tick gap uses an unconditional wait.
    A previous wait or queue stall still shifts this whole block.
    """
    integer(tick, 0, 62*514+257, "Raw tick")
    if type(step) not in (Wait, Every):
        raise ValueError("Place a wait or counted question")
    delay = tick - (step.at if isinstance(step, Every) else 0)
    return (*_delay(delay), step)


@dataclass(frozen=True, init=False)
class Script:
    """One reusable image. Exactly one Every consumes the START count."""
    steps: tuple[Wait | Hold | Every, ...]
    idle: str
    fault: bool

    def __init__(self, *steps, idle="", fault=False):
        if type(fault) is not bool or any(type(s) not in (Hold, Wait, Every) for s in steps):
            raise ValueError("Use Hold, Wait or Every with a Boolean terminal choice")
        if sum(type(s) is Every for s in steps) != 1:
            raise ValueError("One START count requires exactly one Every")
        object.__setattr__(self, "steps", steps)
        object.__setattr__(self, "idle", idle)
        object.__setattr__(self, "fault", fault)

    def delayed(self, ticks):
        """Spend a fixed interval with outputs released before starting."""
        prefix = _delay(ticks)
        if not prefix:
            return self
        return Script(*prefix, *self.steps, idle=self.idle, fault=self.fault)

    def compile(self):
        """Lower to an ordinary checked upload. No host I/O."""
        idle, enabled = _bits(self.idle, 3)
        rows = []
        for step in self.steps:
            rows.extend(step.rows())
            if len(rows) >= 64:
                raise ValueError("Program and terminal exceed the 64 available rows")
        rows.append(Instruction("fault" if self.fault else "halt"))
        return lower(rows, idle_levels=idle, idle_enabled=enabled)

    def inspect(self, count):
        """Compute raw times and costs, conditional on each guard passing."""
        from .calendar import calendar
        return calendar(self, count, len(self.compile().words))

    def trace(self, count, raw=(), *, tx="", ready=None, before=""):
        """Run against raw two-bit input levels from START acceptance.

        At +0 the pads still show 'before' (released on cold start).
        At +1 the new idle setting takes effect.
        Supply TX bits in time order. Use ready={i: t} to make a bit
        wait for queue credit until pre-edge t. Service is ideal by
        default. The actual host and peer need independent checks.
        """
        from .calendar import execute
        self.compile()
        return execute(self, count, raw, tx, ready, before)
