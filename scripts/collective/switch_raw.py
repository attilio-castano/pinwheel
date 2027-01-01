"""Clock-by-clock guard model. No phase index is used in deciding a hit."""
from dataclasses import dataclass

from streaming_wire_cases import require

from .switches import FORCE, SHUT, play, resolved


@dataclass(frozen=True)
class Profile:
    width: int
    k: int

    def __post_init__(self):
        require(self.width in (2, 4) and 2 <= self.k and 4 <= self.period <= 514,
                "Invalid register geometry")

    @property
    def period(self):
        return self.k*self.width

    @property
    def high(self):
        return max(1, self.period-258)

    @property
    def low(self):
        return self.period-2-self.high

    def read(self, stop, end):
        lost, phase = divmod(stop-end-self.high-3, self.period)
        require(lost >= 0 and phase % self.width == 0, "Invalid marker")
        return phase//self.width, lost


@dataclass(frozen=True)
class Raw:
    stop: int
    hits: tuple
    enable: bytes
    inputs: bytes


def run(profile, credits, gate, force, delay=0):
    """Boolean open B and asserting Y. All distances in observer ticks."""
    require(len(gate) == len(force) and delay >= 0, "Bad wave")
    due = 0
    pulse = bytearray(len(gate))
    samples = bytearray()
    hits = []
    for t, (b, v) in enumerate(zip(gate, force, strict=True)):
        y = v or t >= delay and pulse[t-delay]
        samples.append(2*bool(b)+int(not y))
        if len(hits) < credits and t >= due and b and y:
            hits.append(t)
            due = t+profile.period
            start = t+profile.high+3
            end = start+1 if len(hits) == credits else due+2
            require(end <= len(gate), "Short drain")
            pulse[start:end] = b"\1"*(end-start)
    require(len(hits) == credits, "Incomplete drain")
    return Raw(hits[-1]+profile.high+3, tuple(hits), bytes(pulse), bytes(samples))


def simulate(tape, width=4, delay=0, *, wrong=False, late=False):
    profile = Profile(width, tape.n+1)
    mask = resolved(tape)
    require(mask == tuple(x for row in tape.rows for x in row), "Incorrect resolution")
    end = len(mask)*width
    gate, force = bytearray(end), bytearray(end)
    gate[::width] = bytes(x != SHUT for x in mask)
    force[::width] = bytes(x == FORCE for x in mask)
    require(delay in (0, 1), "Expected at most one tick of feedback delay")
    if late and delay:
        # The initial LOW, still driven one tick before phase zero, returns here.
        force[0] = True
    drain = b"\1"*(profile.period*(len(tape.steps)+2)+profile.high+4)
    raw = run(profile, tape.depth+2, gate+drain, force+drain, delay)
    require(play(None, tape.rows) == tape.answer, "Wrong phase prediction")
    require((profile.read(raw.stop, end) != tape.answer) == wrong, "Unexpected clock result")
    return raw
