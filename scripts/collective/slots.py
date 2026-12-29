"""A fixed schedule on one quad host port. No input depends on a reply."""
from dataclasses import dataclass, field

from streaming_wire_cases import require

from .clocked import Port, receive, transaction
from .wires import IDLE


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
