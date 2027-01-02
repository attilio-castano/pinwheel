"""Compile a date schedule without consulting any predicted reply.

One autonomous counted guard produces each named input or literal.
The one-credit receivers may have different output pulse schedules.
An optional split program can supply a subset of the named dates.
"""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from . import bank
from .bank import Tap
from .cadence_pins import ACCEPT
from .flow import natural
from .flow_date_clock import Schedule
from .flow_date_emit import emit, pulse
from .flow_dates import Date, Gap, upper
from .lanes import TAG
from .programs import HALT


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

    def budget(self):
        base = price(self.images, self.plans, self.periods, self.prefix.ratio,
                     self.length, self.release, self.prefix.data,
                     self.prefix.nets+self.schedule.layout.nets)
        return dict(base, stages=self.schedule.layout.depth, producers=len(self.counts),
                    bound=max(self.schedule.bounds()), sample=self.schedule.sample,
                    preload=self.schedule.preload,
                    last_start_end=max((t+size)*k//self.prefix.ratio
                                       for plan, k in zip(self.plans, self.periods, strict=True)
                                       for t, _, size in plan.frames[:1]))


def price(images, plans, periods, slow, length, release, tx, nets):
    """Charge boot up to the longest image, excluding idle from active service."""
    cold = max(bank.cold_size(im.words) for im in images)
    words = sum(len(im.words) for im in images)
    boot = words+len(images)
    frames = [size for plan in plans for _, _, size in plan.frames]
    return dict(devices=len(images), words=words, boot_commands=boot,
                boot_service=245*boot, service=245*boot+sum(frames),
                commands=boot+len(frames), wall=cold+length//slow,
                wall_fast=cold*slow+length, release=release,
                fast_ports=sum(k < slow for k in periods), slow_ports=periods.count(slow),
                tx_bits=tx, rx_bits=1, nets=nets,
                edges=sum(cold+length//k for k in periods))


def counts(schedule, values, provided=()):
    supplied = set(provided)
    caps = schedule.layout.ports
    wanted = {u.term.name for i, u in enumerate(schedule.units)
              if i not in supplied and isinstance(u.term, Date)}
    require(values.keys() == wanted and all(natural(v) and v <= caps[k] for k, v in values.items()),
            "Expected all and only the local input counts")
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


def install(s: Schedule, values, delays=(), *, source=None):
    """Return a full static cold program. Delays are in date-gate ticks."""
    require(source is None or not s.preload, "Only autonomous dates can preload all service")
    prefix = Prefix() if source is None else source.prepare(s)
    lag = s.shifts(delays)
    fixed = dict(prefix.provided)
    sizes = counts(s, values, fixed)
    ratio = prefix.ratio
    images, wires, periods = map(list, (prefix.images, prefix.wires, prefix.periods))
    out, starts = [], []
    release = max(prefix.release, s.release)

    def connect(edge):
        j, n = edge
        loc = out[j]
        return Tap(loc.chip, loc.pin+n, lag[edge]*ratio)

    for i, u in enumerate(s.units):
        if i in fixed:
            out.append(fixed[i])
            continue
        out.append(Tap(len(images), 0))
        images.append(producer(u, s.clock))
        periods.append(ratio)
        wires.append((tuple(connect(key) for key in u.inputs), ()))
        starts.append((s.launch(i), sizes[i]))

    images.append(receiver())
    periods.append(ratio)
    wires.append(((connect((len(s.units)-1, 0)),), ()))
    starts.append((s.sample-2-ACCEPT, 1))
    if s.preload:
        images = [wait(im, t) for im, (t, _) in zip(images, starts, strict=True)]
        starts = [(0, n) for _, n in starts]
    tail = bank.plans(images[len(prefix.images):])
    for plan, (launch, n) in zip(tail, starts, strict=True):
        bank.launch([plan], [n], launch)
    plans = prefix.plans+tuple(tail)
    if s.preload:
        require(all(plan.end == 245 for plan in plans) and release > 245,
                "Not a quiet interval")
    for i, plan in enumerate(plans):
        bank.close(plan, TAG, release*ratio//periods[i], int(i == len(plans)-1))
    length = max(plan.end*k for plan, k in zip(plans, periods, strict=True))
    length += -length % ratio
    return Installation(s, tuple(images), tuple(wires), plans, tuple(periods),
                        tuple(out), sizes, prefix, release, length)
