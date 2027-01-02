"""A closed, passive Flow fabric with simultaneous START and fixed readout.

Each site names conductors in pin order. Share an output name to share
a pull-up. There is no dependence on a simulator, peer or predicted bit.
"""
from collections.abc import Mapping
from dataclasses import dataclass

from . import slots
from .calendar import calendar
from .checks import natural, require
from .contacts import Script
from .slots import ACCEPT, FRAME, TAG, Tap


@dataclass(frozen=True)
class Site:
    script: Script
    inputs: tuple = ()
    outputs: tuple = ()

    def __post_init__(self):
        require(type(self.script) is Script, "Each site needs a script")
        for pins, width in ((self.inputs, 2), (self.outputs, 3)):
            require(type(pins) is tuple and len(pins) <= width and
                    all(p is None or type(p) is str and p for p in pins),
                    f"Use up to {width} net names in pin order, None for unused pins")


@dataclass(frozen=True)
class Transfer:
    names: tuple[str, ...]
    scripts: tuple[Script, ...]
    images: tuple
    wires: tuple
    plans: tuple
    periods: tuple
    length: int
    calendars: tuple
    deadline: int

    @property
    def release(self):
        return max(FRAME, ACCEPT+self.deadline)

    def budget(self):
        return slots.price(self, release=self.release, rx=sum(c.rx_bits for c in self.calendars))


def _passive(image):
    require(image.idle_enabled == 0, "Release all outputs at rest")
    for op in image.source.instructions:
        if c := op.cell:
            require(not c.transmit, "Use a serviced host schedule for TX")
            high = c.low_levels | c.high_levels | c.last_low_levels | c.last_high_levels
            require(not high, "A passive fabric cannot drive high")
        if op.pins:
            require(not op.pins.levels, "A passive fabric cannot drive high")
        require(op.operation != "fault", "This readout expects completion")


@dataclass(frozen=True)
class Fabric:
    names: tuple[str, ...]
    scripts: tuple[Script, ...]
    images: tuple
    wires: tuple

    def load(self, counts, *, deadline=None, lag=0):
        """Bind local counts, with optional simulated delay per driver.

        The deadline is a check on execution relative to accepted START.
        If given, it may rely on stronger assumptions than local bounds.
        No script is recompiled. No predicate is evaluated here.
        """
        require(isinstance(counts, Mapping) and counts.keys() == set(self.names),
                "Supply exactly one START count per site")
        sizes = tuple(counts[n] for n in self.names)
        times = tuple(calendar(s, n, len(im.words))
                      for s, n, im in zip(self.scripts, sizes, self.images, strict=True))
        require(all(t.rx_bits <= 64 for t in times), "RX exceeds the two unserviced queue entries")
        if deadline is None:
            bounds = [t.retained.latest for t in times]
            require(None not in bounds, "Give a deadline to test an unbounded wait")
            deadline = max(bounds)
        require(natural(deadline) and all(t.retained.earliest <= deadline for t in times),
                "Deadline precedes earliest completion")
        if isinstance(lag, Mapping):
            require(lag.keys() <= set(self.names) and all(map(natural, lag.values())),
                    "Expect nonnegative delays by site")
            delays = tuple(lag.get(n, 0) for n in self.names)
        else:
            require(natural(lag), "Expect nonnegative delay")
            delays = (lag,)*len(sizes)

        def line(bus):
            return tuple(Tap(t.chip, t.pin, delays[t.chip]) for t in bus)

        wires = tuple((line(x), line(y)) for x, y in self.wires)
        plans = slots.plans(self.images)
        slots.launch(plans, sizes, 0)
        for plan, t in zip(plans, times, strict=True):
            slots.close(plan, TAG, ACCEPT+deadline, t.rx_bits)
        return Transfer(self.names, self.scripts, self.images, wires, tuple(plans),
                        (1,)*len(plans), max(p.end for p in plans), times, deadline)


def fabric(**sites):
    """Compile simultaneous idle-released sites. Inputs left open read high."""
    members = tuple(sites.values())
    require(members and all(type(s) is Site for s in members), "Name at least one site")
    drivers = {}
    for i, member in enumerate(members):
        for j, net in enumerate(member.outputs):
            if net is not None:
                drivers.setdefault(net, []).append(Tap(i, j))
    inputs = {n for site in members for n in site.inputs if n is not None}
    require(inputs == drivers.keys(), "Each named net needs a driver and a receiver")
    wires = tuple(tuple(tuple(drivers.get(n, ())) for n in (s.inputs+(None, None))[:2])
                  for s in members)
    slots.nets(wires)
    scripts = tuple(s.script for s in members)
    images = tuple(s.compile() for s in scripts)
    for image in images:
        _passive(image)
    return Fabric(tuple(sites), scripts, images, wires)
