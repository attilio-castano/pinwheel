"""Checked joins for direct-register programs. See FlowStage and FlowLibrary.

A boundary describes a family of registers. Each bit site is ready (1)
or A-held (0). Other sites start in specified holds or ready. Nothing
is read or written at a join. This checks shape compatibility, not a
user-supplied stage's semantics. Check the latter against an oracle or
a proof. Only the flat Program is needed to emit physical packets.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .flow import Holds, Program, natural
from .flow_register import mask
from .flow_route import on, unmetered


@dataclass(frozen=True)
class Register:
    bits: int = 0
    fixed: Holds = Holds()

    def __post_init__(self):
        require(natural(self.bits) and isinstance(self.fixed, Holds) and
                not self.bits & (self.fixed.early | self.fixed.late), "Aliased register")

    def contains(self, other):
        """Every representation of other is valid here, for every bit pattern."""
        return (self.fixed.late == other.fixed.late and not other.bits & ~self.bits
                and other.fixed.early & ~self.bits == self.fixed.early)

    def encode(self, ready):
        require(natural(ready) and not ready & ~self.bits, "Unknown bit")
        return Holds(self.fixed.early | (self.bits ^ ready), self.fixed.late)

    def decode(self, holds):
        require(self.contains(Register(fixed=holds)), "Unexpected holds")
        return self.bits & ~holds.early

    def route(self, mapping):
        def move(v):
            return sum(1 << j for i, j in enumerate(mapping) if v >> i & 1)
        return Register(move(self.bits), Holds(move(self.fixed.early), move(self.fixed.late)))


@dataclass(frozen=True)
class Stage:
    start: Register
    program: Program
    finish: Register

    def __post_init__(self):
        require(isinstance(self.program, Program) and all(
            isinstance(e, Register) and
            (e.bits | e.fixed.early | e.fixed.late) <= self.program.group
            for e in (self.start, self.finish)), "Register outside installation")

    def __add__(self, other):
        require(isinstance(other, Stage) and other.start.contains(self.finish),
                "Incompatible registers")
        return Stage(self.start, self.program + other.program, other.finish)

    def route(self, sites, mapping):
        mapping = tuple(mapping)
        p = on(self.program, sites, mapping)
        return Stage(self.start.route(mapping), p, self.finish.route(mapping))

    def unmetered(self):
        return Stage(self.start, unmetered(self.program), self.finish)

    def report(self, x=0):
        """Offline cost and contract check for a single input."""
        r = self.program.report(self.start.encode(x))
        self.finish.decode(r.finish)
        return r

    def result(self, x=0):
        return self.finish.decode(self.report(x).finish)


def direct(p):
    """Declare a direct register on every site of this program."""
    reg = Register(p.group)
    return Stage(reg, p, reg)


def equip(stage):
    """Reserve one additional ready site for screening and calendar service."""
    n = stage.program.sites
    return stage.route(n+1, range(n))


def repair(q):
    """Fold all reporters. Leave a ready controller. Drop the original questions."""
    return Stage(Register(), unmetered(q.program()), Register(mask(q.n)))
