"""An ideal two-wire ballot and a two-word program per device.

Devices 1..3 drive only A, devices 4..7 only B. Every device
samples both inputs. Python indices and mask bits start at 0.
"""
from dataclasses import dataclass
from functools import lru_cache

from streaming_compile import integer
from streaming_wire_cases import require

from .flow import BOTH, Every, Holds, Program, Script, Slot, Vote, sinks

PEERS = range(7)
BANKS = (0b0000111, 0b1111000)
PREDICATE = Program(7, (Slot(a=Vote(BANKS[0]), b=Vote(BANKS[1]), sample=BOTH),))


def ballot(yes: bool, low: int = 8, probe: bool = False, tries: int = 1):
    """Sink output 0 for yes. The optional probe on output 1 is private."""
    if type(yes) is not bool or type(probe) is not bool:
        raise ValueError("Expected a proposal and a probe switch")
    integer(low, 1, 256, "Ballot delay")
    integer(tries, 1, 255, "Ballot tests")
    vote = sinks(int(yes))
    initial = sinks(int(yes)+2*probe)
    return Script(Every(low+3, at=low+1, drive=(initial, vote), until="00", within=tries))


@lru_cache(maxsize=128, typed=True)
def program(yes: bool, low: int = 8, probe: bool = False, tries: int = 1):
    return ballot(yes, low, probe, tries).compile()


@dataclass(frozen=True)
class Election:
    proposals: int
    fault: int | None = None
    wave: str = "0"
    low: int = 8
    probe: bool = True

    def __post_init__(self):
        if type(self.proposals) is not int or not 0 <= self.proposals < 128:
            raise ValueError("Expected seven proposals")
        if self.fault is not None and (type(self.fault) is not int or self.fault not in PEERS):
            raise ValueError("Unknown fault location")
        if not isinstance(self.wave, str) or not self.wave or set(self.wave) - {"0", "1"}:
            raise ValueError("Fault actions must be a nonempty bit string")
        if type(self.low) is not int or not 1 <= self.low <= 256 or type(self.probe) is not bool:
            raise ValueError("Use 1..256 LOW ticks and a Boolean probe")

    @property
    def sample(self):
        return self.low+1

    @property
    def good(self):
        return 127 if self.fault is None else 127 ^ (1 << self.fault)

    def act(self, tick):
        """A single bit holds forever. Longer scripts start at START and release outside."""
        if self.fault is None:
            return False
        if len(self.wave) == 1:
            return self.wave == "1"
        return 0 <= tick < len(self.wave) and self.wave[tick] == "1"

    def vote(self, i):
        return bool(self.proposals & (1 << i))

    def live(self):
        return (self.proposals & self.good) | ((127 ^ self.good) if self.act(self.sample) else 0)

    def decision(self):
        """One *common* sample, using active-low inputs A and B."""
        sinks = self.live()
        return all(sinks & bank for bank in BANKS)

    def check(self):
        """Compare only the ideal predicate with two sample times on one wire."""
        result = PREDICATE.report(Holds(early=127 ^ self.live()))
        answer = self.decision()
        require(answer == bool(result.count), "Different Flow predicate")
        honest = {self.vote(i) for i in PEERS if self.fault != i}
        require(answer in honest, "Violated unanimity")
        return answer


def trials():
    """128 proposals, then 7 fault locations × 64 honest assignments × 2 sampled actions."""
    yield from map(Election, range(128))
    for i in PEERS:
        for mask in range(128):
            if not mask & (1 << i):
                yield Election(mask, i, "0")
                yield Election(mask, i, "1")
