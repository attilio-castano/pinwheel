"""Schedules and passive nets for a fixed set of quad host ports.

No request depends on a reply. Construct and price the whole plan
without a simulator. Each output pad can belong to only one net.
"""
from dataclasses import dataclass, field

from streaming_transport import Opcode, command, decode_response, require_accepted

from .checks import require

IDLE = dict(csn=1, sck=0, mosi=0)

# All offsets count from the deselected tick at the head of a frame.
ACCEPT = 90  # START is accepted after 44 request nibbles and the closing edge
FRAME = 245  # one ordinary transaction, including its response
TAG = (1 << 16) | 1  # first generation, first transfer after a cold upload


@dataclass(frozen=True)
class Tap:
    chip: int
    pin: int
    delay: int = 0

    def __post_init__(self):
        require(all(type(x) is int and x >= 0 for x in (self.chip, self.pin, self.delay))
                and self.pin < 3, "Invalid tap")


def nets(wires):
    """Collect passive nets as driver pads → input pads. Ignore order and delays.

    A driver belongs to only one conductor. If two inputs hear even one
    common pad, they must hear the same set of pads. Empty inputs are
    tied high. This recovers topology, independent of any waveform.
    """
    owner, receivers = {}, {}
    for chip, pair in enumerate(wires):
        require(len(pair) == 2, "Expected two inputs per chip")
        for pin, line in enumerate(pair):
            if not line:
                continue
            require(all(isinstance(t, Tap) and t.chip < len(wires) for t in line), "Missing driver")
            pads = tuple(sorted((t.chip, t.pin) for t in line))
            require(len(set(pads)) == len(pads), f"Repeated driver at input {(chip, pin)}")
            for pad in pads:
                require(owner.setdefault(pad, pads) == pads, f"Output {pad} would short two nets")
            receivers.setdefault(pads, []).append((chip, pin))
    return {pads: tuple(inputs) for pads, inputs in receivers.items()}


def transaction(request):
    """Ordinary WRITEs, COMMIT, START and RELEASE cost 245. Allow 3 extra bulk clocks."""
    packet = request.packet
    frames = [IDLE]
    for k in reversed(range(44)):
        frames.extend(dict(csn=0, sck=i, mosi=(packet >> (4*k)) & 15) for i in (0, 1))
    gap = 53 if request.opcode in (Opcode.EXCHANGE0, Opcode.EXCHANGE32, Opcode.EXCHANGE64) else 50
    frames.extend([IDLE] * (1 + gap))
    frames.extend(dict(csn=0, sck=i, mosi=0) for _ in range(52) for i in (0, 1))
    frames.append(IDLE)
    return frames


def receive(request, samples):
    """Check READY at the cut before shifting out the first response nibble."""
    require(samples[-106]["ready"] and not samples[-1]["ready"], "Bad READY handshake")
    packet = 0
    for sample in samples[-104:-1:2]:
        packet = (packet << 4) | sample["miso"]
    result = require_accepted(decode_response(packet, request.sequence))
    require(not result.fault, "Unexpected engine fault")
    return result


def boot(chip, image, *, gap=0):
    """Install after reset and gap deselected clocks. The default inputs are low."""
    from pad_io import PadDrive

    require(type(gap) is int and gap >= 0, "Bad boot gap")
    drive = PadDrive(levels=0, enabled=3)
    chip.tick(**IDLE, initialize=1, drive=drive)
    for _ in range(gap):
        chip.tick(**IDLE, drive=drive)
    upload = [command(i, Opcode.WRITE, address=i, word=w) for i, w in enumerate(image.words)]
    n = len(upload)
    upload.append(command(n, Opcode.COMMIT, count=n, idle_levels=image.idle_levels,
                          idle_enabled=image.idle_enabled))
    for request in upload:
        samples = [chip.tick(**p, drive=drive) for p in transaction(request)]
        result = receive(request, samples)
    require(result.generation == 1 and result.valid and result.transfer == 0, "Wrong cold image")
    return len(upload)


@dataclass
class Port:
    sequence: int

    def issue(self, opcode, **fields):
        request = command(self.sequence, opcode, **fields)
        self.sequence += 1
        return request


@dataclass
class Schedule:
    port: Port
    frames: list = field(default_factory=list)

    @property
    def end(self):
        start, _, size = self.frames[-1]
        return start + size

    def add(self, start, opcode, **operands):
        require(not self.frames or start >= self.end, "Overlapping or unordered requests")
        request = self.port.issue(opcode, **operands)
        script = transaction(request)
        self.frames.append((start, request, len(script)))

    def play(self, first, replies):
        """Yield one pin frame at a time and collect a checked response."""
        tick = first
        for start, req, size in self.frames:
            require(tick <= start, "Cannot start in the middle of a request")
            for _ in range(tick, start):
                yield IDLE
            samples = []
            for pins in transaction(req):
                samples.append((yield pins))
            require(len(samples) == size, "Transaction length changed")
            replies.append(receive(req, samples))
            tick = start+size
        while True:
            yield IDLE


def plans(images):
    return [Schedule(Port(1+len(image.words))) for image in images]


def launch(plans, counts, start):
    for plan, n in zip(plans, counts, strict=True):
        plan.add(start, Opcode.START, expected_generation=1, bit_count=n)


def close(plan, tag, end, length=0, *, offset=0):
    """Retrieve up to two queued chunks after an input-independent deadline."""
    require(0 <= length <= 64, "RX exceeds the queue")
    tick = max(end, plan.end)
    for i in range(0, length, 32):
        plan.add(tick, Opcode.EXCHANGE0, tag=tag, tx_offset=offset, rx_ack=i)
        tick = plan.end
    if length:
        plan.add(tick, Opcode.EXCHANGE0, tag=tag, tx_offset=offset, rx_ack=length)
        tick = plan.end
    plan.add(tick, Opcode.RELEASE, tag=tag)


def cold_size(words):
    return 1 + FRAME*(1+len(words))


def price(job, *, release, slow=1, tx=0, rx=1):
    """Charge boot up to the longest image, excluding idle from active service."""
    images, periods, length = job.images, job.periods, job.length
    require(len(images) == len(job.plans) == len(periods) == len(job.wires) > 0,
            "Missing images, scripts, clocks or wiring")
    cold = max(cold_size(im.words) for im in images)
    words = sum(len(im.words) for im in images)
    boot = words+len(images)
    frames = [size for plan in job.plans for _, _, size in plan.frames]
    return dict(devices=len(images), words=words, boot_commands=boot,
                boot_service=FRAME*boot, service=FRAME*boot+sum(frames),
                commands=boot+len(frames), wall=cold+length//slow,
                wall_fast=cold*slow+length, release=release,
                fast_ports=sum(k < slow for k in periods), slow_ports=periods.count(slow),
                tx_bits=tx, rx_bits=rx, nets=len(nets(job.wires)),
                edges=sum(cold+length//k for k in periods))


def together(network, plans, *, first=0, observe=None):
    """One independent quad port per endpoint. Only buffer one reply per port."""
    logs = [[] for _ in plans]
    scripts = [p.play(first, log) for p, log in zip(plans, logs, strict=True)]
    drive = [next(s) for s in scripts]
    for tick in range(first, max(p.end for p in plans)):
        samples = network.step(parallel=drive)
        if observe:
            observe(tick, samples)
        drive = [s.send(q) for s, q in zip(scripts, samples, strict=True)]
    for p, log in zip(plans, logs, strict=True):
        require(len(log) == len(p.frames), "Incomplete host script")
    return logs


def independent(network, plans, observe):
    """Scripts and replies advance only on their own local clock.
    Keep every clock running until the last response has been read.
    """
    count = len(plans)
    require(count == len(network.chips), "Need one plan per clock")
    logs = [[] for _ in plans]
    scripts = [p.play(0, log) for p, log in zip(plans, logs, strict=True)]
    drive = [next(s) for s in scripts]
    ticks = [0]*count
    ends = [p.end for p in plans]
    while any(k < n for k, n in zip(ticks, ends, strict=True)):
        for i, sample in enumerate(network.step(per_clock=drive)):
            if sample is not None:
                observe(i, ticks[i], sample)
                drive[i] = scripts[i].send(sample)
                ticks[i] += 1
    for p, log in zip(plans, logs, strict=True):
        require(len(log) == len(p.frames), "Incomplete independent script")
    return logs, ticks
