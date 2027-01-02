"""Compile a date schedule without consulting any predicted reply.

One autonomous counted guard produces each named input or literal.
The one-credit receivers may have different output pulse schedules.
An optional split program can supply a subset of the named dates.
"""
from collections.abc import Mapping
from copy import deepcopy
from dataclasses import dataclass

from streaming_transport import MAX_BITS

from . import slots
from .checks import natural, require
from .contacts import Every, Script
from .flow_date_clock import Schedule
from .flow_date_emit import emit
from .flow_dates import Date, Gap, upper
from .slots import ACCEPT, FRAME, TAG, Tap


def producer(unit, timing):
    # A count encodes the local date. At a gate, the first uncovered
    # tick replaces that count as the origin of the outgoing pulses.
    if isinstance(unit.term, Gap):
        step = Every(4, at=2, until="1")
    else:
        step = Every(timing.period, at=timing.period-2, until="")
    return Script(step, *emit(timing, unit.offsets))


def receiver():
    return Script(Every(4, at=2, sample=0, until=""))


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
    scripts: tuple[Script, ...]  # one per port after the optional prefix

    def budget(self):
        base = slots.price(self, slow=self.prefix.ratio, release=self.release, tx=self.prefix.data)
        require(base["nets"] == self.prefix.nets+self.schedule.layout.nets, "Wrong net count")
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
    scripts: tuple[Script, ...]  # local sources in order, after any external prefix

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

        tail = slots.plans(self.images[len(p.images):])
        local = [n for n in sizes if n is not None] + [1]
        for plan, launch, n in zip(tail, self.launches, local, strict=True):
            slots.launch([plan], [n], launch)
        # close appends to a plan. Two loads must never share a mutable host.
        plans = deepcopy(p.plans)+tuple(tail)
        periods = p.periods+(ratio,)*len(tail)
        release = max(p.release, s.release)
        if s.preload:
            require(all(plan.end == FRAME for plan in plans) and release > FRAME,
                    "Not a quiet interval")
        for i, plan in enumerate(plans):
            slots.close(plan, TAG, release*ratio//periods[i], int(i == len(plans)-1))
        length = max(plan.end*k for plan, k in zip(plans, periods, strict=True))
        length += -length % ratio
        return Installation(s, self.images, tuple(wires), plans, periods, self.outputs,
                            sizes, p, release, length, tuple(values.items()), tuple(lag.items()), self.scripts)


def compile_dates(s: Schedule, *, source=None):
    """Choose every word, pad, launch time and copy before binding local counts."""
    require(source is None or not s.preload, "Only autonomous dates can preload all service")
    prefix = Prefix() if source is None else source.prepare(s)
    fixed = dict(prefix.provided)
    scripts = []
    out, starts = [], []
    for i, u in enumerate(s.units):
        if i in fixed:
            out.append(fixed[i])
            continue
        if not isinstance(u.term, Gap):
            require(upper(u.term) < MAX_BITS, "Private input may exceed the counter")
        out.append(Tap(len(prefix.images)+len(scripts), 0))
        scripts.append(producer(u, s.clock))
        starts.append(s.launch(i))
    scripts.append(receiver())
    starts.append(s.sample-2-ACCEPT)
    if s.preload:
        scripts = [script.delayed(t) for script, t in zip(scripts, starts, strict=True)]
        starts = [0]*len(starts)
    images = prefix.images+tuple(script.compile() for script in scripts)
    return Program(s, images, tuple(out), tuple(starts), prefix, tuple(scripts))


def install(s: Schedule, values, delays=(), *, source=None):
    """Research adapter. Also permits out-of-contract delays for negative trials."""
    return compile_dates(s, source=source)._bind(values, s.shifts(delays))
