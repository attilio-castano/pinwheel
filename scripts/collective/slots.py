"""A fixed schedule on one quad host port. No input depends on a reply."""
from dataclasses import dataclass, field

from streaming_wire_cases import require

from .clocked import Port, receive, transaction
from .wires import IDLE


@dataclass
class Schedule:
    port: Port
    frames: list = field(default_factory=list)
    pins: dict = field(default_factory=dict)

    @property
    def end(self):
        start, _, size = self.frames[-1]
        return start + size

    def add(self, start, opcode, **operands):
        require(not self.frames or start >= self.end, "Overlapping or unordered requests")
        request = self.port.issue(opcode, **operands)
        script = transaction(request)
        self.frames.append((start, request, len(script)))
        self.pins.update(enumerate(script, start))

    def drive(self, tick):
        return self.pins.get(tick, IDLE)

    def decode(self, first, log):
        require(self.frames[0][0] >= first and self.end <= first+len(log), "Incomplete port trace")
        return [receive(q, log[t-first:t-first+n]) for t, q, n in self.frames]
