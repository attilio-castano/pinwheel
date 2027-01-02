"""A fixed schedule on one quad host port. No input depends on a reply."""
from dataclasses import dataclass, field

from pad_io import PadDrive
from streaming_transport import Opcode, command, decode_response, require_accepted
from streaming_wire_cases import require

from .wires import IDLE

# All offsets count from the deselected tick at the head of a frame.
ACCEPT = 90  # START is accepted after 44 request nibbles and the closing edge
FRAME = 245  # one ordinary transaction, including its response
TAG = (1 << 16) | 1  # first generation, first transfer after a cold upload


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
