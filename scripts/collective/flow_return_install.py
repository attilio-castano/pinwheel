"""Place a chain of date handoffs and a final metered program.

One initial cold upload. Every address and intermediate grant is
absent from the host plan. All ports have fixed times from reset.
"""
from dataclasses import dataclass, replace

from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_wire_cases import require

from . import bank, duplex_install
from .bank import Tap
from .checks import natural
from .duplex_install import ORIGIN
from .flow import Program
from .flow_date_install import Prefix
from .flow_return import Handoff
from .programs import HALT
from .slots import ACCEPT, TAG, price


@dataclass(frozen=True)
class Delays:
    """Additional wire delays in whole slow clocks, specified per receiver."""
    data: tuple[int, ...] = ()  # source binding order
    clock: int = 0
    reply: int = 0

    def expand(self, port):
        n = len(port.source.bindings)
        require(type(self.data) is tuple and len(self.data) in (0, n) and
                all(map(natural, self.data+(self.clock, self.reply))), "Invalid wire delays")
        return replace(self, data=self.data or (0,)*n)

    def valid(self, port):
        return port.window.permits(port.hit, max(self.data, default=0), self.clock, self.reply)


def adapter(hit):
    trigger = Instruction("stream", Cell(), Guard(3, 2 if hit else 3))
    mark = Instruction("drive_wait", guard=Guard(), pins=Pins(enabled=1))
    return lower([trigger, mark, HALT])


@dataclass(frozen=True)
class Block:
    program: Program
    position: int                    # first chip in this block
    origin: int                      # first slot in slow clocks after boot
    body: Prefix | duplex_install.Installation
    output: Handoff | None           # none only for the final block
    adapter: int | None              # incoming adapter, absent on first block

    @property
    def shift(self):
        return self.origin-ORIGIN

    @property
    def fast(self):
        return self.program.sites+(2 if self.output else 3)

    def returns(self, delay):
        """The unmodified split bus is sampled by every detector and the final meter."""
        q, base = self.program.sites, self.fast
        extra = () if self.adapter is None else (Tap(self.adapter, 0, 2*delay.reply),)
        for i, pair in enumerate(self.body.wires):
            net = [tuple(replace(t, chip=t.chip+self.position) for t in side) for side in pair]
            if base+q <= i < base+2*q:
                net[1] += extra
            if i == base+2*q and self.output is None:
                net[0] += extra
            yield tuple(net)

    def pulses(self, delay):
        return tuple(Tap(self.position+2*self.program.sites+2+i, 1, 2*lag)
                     for (_, i), lag in zip(self.output.source.bindings, delay.data, strict=True))


@dataclass(frozen=True)
class Installation:
    blocks: tuple[Block, ...]
    policy: str
    delays: tuple[Delays, ...]
    images: tuple
    wires: tuple
    plans: tuple
    periods: tuple
    release: int
    length: int

    def budget(self):
        active = [b.program.sites for b in self.blocks]
        tx = sum(b.body.data for b in self.blocks[:-1])+self.blocks[-1].body.price()["tx_bits"]
        nets = sum(n+2 for n in active)+3+len(self.delays)
        base = price(self, slow=2, release=self.release, tx=tx)
        require(base["nets"] == nets, "Wrong chain wiring")
        return dict(base, origins=[b.origin for b in self.blocks], sites=active,
                    slots=[len(b.program.slots) for b in self.blocks],
                    adapters=len(self.delays), image_depth=max(len(i.words) for i in self.images),
                    adapter_launch=[b.origin-2-ACCEPT for b in self.blocks[1:]])


def install(port, p, policy, delays=()):
    """A block with q sites uses 3q+2 devices and its own public bus and strobe.

    The final block adds four devices to measure slots and read the policy.
    Every seam adds one wire and one three-row device. No data-dependent
    setup or host timing. A response inside the address range is required.
    """
    require(isinstance(port, Handoff), "Need a source")
    port.check(p)
    steps = port.pipeline()
    require(not delays or len(delays) == len(steps), "Wrong number of delays")
    delays = tuple(d.expand(s) for d, s in zip(delays or (Delays(),)*len(steps), steps, strict=True))
    blocks = []
    wires, images, plans, periods = [], [], [], []
    origin, release = ORIGIN, 0
    ends = []
    for k, step in enumerate(steps+(None,)):
        if step is not None:
            program, body = step.source.program, step.source.prepare(step.plan())
        else:
            program, body = p, duplex_install.install(p.split(policy))
        delay = delays[k-1] if k else Delays()
        bridge = len(images)+len(body.images) if k else None
        block = Block(program, len(images), origin, body, step, bridge)
        release = max(release, block.shift+body.release)
        images.extend(body.images)
        periods.extend(body.periods)
        wires.extend(block.returns(delay))
        for plan, period in zip(body.plans, body.periods, strict=True):
            skew = 2*block.shift//period
            plans.append(replace(plan, frames=[(t+skew, req, n) for t, req, n in plan.frames]))
            if step is not None:
                ends.append(len(plans)-1)

        if k:
            source = blocks[-1]
            images.append(adapter(source.output.hit))
            periods.append(2)
            strobe = (Tap(block.position+program.sites, 0, 2*delay.clock),)
            wires.append((source.pulses(delay), strobe))
            plan, = bank.plans(images[-1:])
            bank.launch([plan], [1], origin-2-ACCEPT)
            ends.append(len(plans))
            plans.append(plan)
        blocks.append(block)
        if step is not None:
            origin = block.shift+step.source.base+12*step.skip+step.window.phase

    for i in ends:
        bank.close(plans[i], TAG, 2*release//periods[i])
    length = max(plan.end*t for plan, t in zip(plans, periods, strict=True))
    length += length % 2
    require(len(images) == len(wires) == len(plans), "Wrong number of connections")
    return Installation(tuple(blocks), policy, delays, tuple(images), tuple(wires),
                        tuple(plans), tuple(periods), release, length)
