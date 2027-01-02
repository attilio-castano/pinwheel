"""Compile a date schedule without consulting any predicted reply.

One autonomous counted guard produces each named input or literal.
The one-credit receivers may have different output pulse schedules.
An optional split program can supply a subset of the named dates.
"""
from collections.abc import Mapping
from copy import deepcopy
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from . import bank
from .bank import Tap
from .checks import natural
from .flow_date_clock import Schedule
from .flow_date_emit import emit, pulse
from .flow_dates import Date, Gap, upper
from .programs import HALT
from .slots import ACCEPT, FRAME, TAG


def producer(unit, timing):
    gate = isinstance(unit.term, Gap)
    stream = Instruction("stream", Cell(low_cycles=1 if gate else timing.period-3),
                         Guard(1, 1) if gate else Guard())
    return lower([stream, *emit(timing, unit.offsets), HALT])


def wait(image, ticks):
    """Equalize START times by paying extra pulse rows, with all pads released."""
    require(ticks >= 4, "Cannot encode a short delay")
    rows = (ticks+513)//514
    require(rows+len(image.words) <= 64, "No room for alignment")
    head = []
    for n in range(rows, 0, -1):
        width = min(514, ticks-4*(n-1))
        head.append(pulse(0, width))
        ticks -= width
    return lower(head+list(image.source.instructions))


def receiver():
    return lower([Instruction("stream", Cell(receive=True), Guard()), HALT])


@dataclass(frozen=True)
class Prefix:
    """Optional, freshly allocated prefix. All closing frames are added here."""
    images: tuple = ()
    wires: tuple = ()
    periods: tuple = ()
    plans: tuple = ()
    provided: tuple = ()  # (unit index, physical output Tap)
    release: int = 0
    data: int = 0
    nets: int = 0
    ratio: int = 1


@dataclass(frozen=True)
class Installation:
    schedule: Schedule
    images: tuple
    wires: tuple
    plans: tuple
    periods: tuple
    outputs: tuple[Tap, ...]
    counts: tuple[int | None, ...]
    prefix: Prefix
    release: int
    length: int
    inputs: tuple
    delays: tuple

    def budget(self):
        base = bank.price(self.images, self.plans, self.periods, self.prefix.ratio,
                          self.length, self.release, self.prefix.data,
                          self.prefix.nets+self.schedule.layout.nets)
        return dict(base, stages=self.schedule.layout.depth, producers=len(self.counts),
                    bound=max(self.schedule.bounds()), sample=self.schedule.sample,
                    preload=self.schedule.preload,
                    last_start_end=max((t+size)*k//self.prefix.ratio
                                       for plan, k in zip(self.plans, self.periods, strict=True)
                                       for t, _, size in plan.frames[:1]))


def counts(schedule, values, provided=()):
    supplied = set(provided)
    caps = schedule.layout.ports
    wanted = {u.term.name for i, u in enumerate(schedule.units)
              if i not in supplied and isinstance(u.term, Date)}
    require(isinstance(values, Mapping) and values.keys() == wanted,
            f"Expected all and only the local input counts {sorted(wanted)}")
    for name, v in values.items():
        require(natural(v) and v <= caps[name], f"Expected {name} in 0..{caps[name]}")
    result = []
    for i, u in enumerate(schedule.units):
        if i in supplied:
            result.append(None)
        elif isinstance(u.term, Gap):
            result.append(1)
        else:
            require(upper(u.term) < MAX_BITS, "Private input may exceed the counter")
            result.append(1+(values[u.term.name] if isinstance(u.term, Date) else u.term))
    return tuple(result)


@dataclass(frozen=True)
class Program:
    """A fully lowered network. No local input dates or gate results yet."""
    schedule: Schedule
    images: tuple
    outputs: tuple[Tap, ...]
    launches: tuple[int, ...]
    prefix: Prefix

    def load(self, values, *, delays=()):
        """Bind local counts and optional simulated flight times. Refuse unproved bounds."""
        lag = self.schedule.shifts(delays)
        require(self.schedule.certified(lag), "Wire delay outside the compiled timing guarantee")
        return self._bind(values, lag)

    def _bind(self, values, lag):
        s, p = self.schedule, self.prefix
        sizes = counts(s, values, dict(p.provided))
        ratio = p.ratio

        def connect(edge):
            j, n = edge
            loc = self.outputs[j]
            return Tap(loc.chip, loc.pin+n, lag[edge]*ratio)

        wires = list(p.wires)
        for u, count in zip(s.units, sizes, strict=True):
            if count is not None:
                wires.append((tuple(connect(key) for key in u.inputs), ()))
        wires.append(((connect((len(s.units)-1, 0)),), ()))

        tail = bank.plans(self.images[len(p.images):])
        local = [n for n in sizes if n is not None] + [1]
        for plan, launch, n in zip(tail, self.launches, local, strict=True):
            bank.launch([plan], [n], launch)
        # close appends to a plan. Two loads must never share a mutable host.
        plans = deepcopy(p.plans)+tuple(tail)
        periods = p.periods+(ratio,)*len(tail)
        release = max(p.release, s.release)
        if s.preload:
            require(all(plan.end == FRAME for plan in plans) and release > FRAME,
                    "Not a quiet interval")
        for i, plan in enumerate(plans):
            bank.close(plan, TAG, release*ratio//periods[i], int(i == len(plans)-1))
        length = max(plan.end*k for plan, k in zip(plans, periods, strict=True))
        length += -length % ratio
        return Installation(s, self.images, tuple(wires), plans, periods, self.outputs,
                            sizes, p, release, length, tuple(values.items()), tuple(lag.items()))


def compile_dates(s: Schedule, *, source=None):
    """Choose every word, pad, launch time and copy before binding local counts."""
    require(source is None or not s.preload, "Only autonomous dates can preload all service")
    prefix = Prefix() if source is None else source.prepare(s)
    fixed = dict(prefix.provided)
    images = list(prefix.images)
    out, starts = [], []
    for i, u in enumerate(s.units):
        if i in fixed:
            out.append(fixed[i])
            continue
        if not isinstance(u.term, Gap):
            require(upper(u.term) < MAX_BITS, "Private input may exceed the counter")
        out.append(Tap(len(images), 0))
        images.append(producer(u, s.clock))
        starts.append(s.launch(i))
    images.append(receiver())
    starts.append(s.sample-2-ACCEPT)
    if s.preload:
        images = [wait(im, t) for im, t in zip(images, starts, strict=True)]
        starts = [0]*len(starts)
    return Program(s, tuple(images), tuple(out), tuple(starts), prefix)


def install(s: Schedule, values, delays=(), *, source=None):
    """Research adapter. Also permits out-of-contract delays for negative trials."""
    return compile_dates(s, source=source)._bind(values, s.shifts(delays))
