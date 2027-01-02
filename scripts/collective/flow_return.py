"""A Flow program can select a B vote in another program by time alone.

    src, skip = two_providers.gap()
    job = Handoff(src, rows=two_providers.n+1, skip=skip)
    crew = directory.choose(job)
    reader = query(crew.rows, accept=0b10)
    p, policy = reader

The installer uses the fixed programs. Only the oracle adds a virtual
voter, to predict the result independently of the new physical connection.
See FlowReturnWindow through FlowReturnOverlay.
"""
from dataclasses import dataclass, replace

from streaming_wire_cases import require

from .flow import BOTH, Program, Pulse, Quiet, Slot, Vote, natural
from .flow_date_attach import Exit
from .flow_date_clock import Timing
from .flow_dates import first_free
from .flow_register import mask


def virtual(p, slot):
    """Supply an always-ready sender at precisely one slot for checking."""
    if slot is None:
        return p
    require(natural(slot) and slot < len(p.slots), "Missing receiving slot")
    op = p.slots[slot]
    b = op.b or Vote(0)
    fields = list(p.slots)
    fields[slot] = replace(op, b=Vote(b.speakers | (1 << p.sites), b.listeners))
    return Program(p.sites+1, tuple(fields))


@dataclass(frozen=True)
class Window:
    phase: int = 8
    width: int = 12

    def __post_init__(self):
        require(natural(self.phase) and natural(self.width) and 12 <= self.width <= 17,
                "Unsupported detector pulse selection")

    def permits(self, hit, data, clock, reply):
        """See Return.Fits, Return.Enough and Return.exactOverlay."""
        u, w = self.phase, self.width
        return (data <= u and u+clock+(2 if hit else 0) < 12 and
                u+clock+2 < w and w+data <= 12+u and clock+reply <= 1)


@dataclass(frozen=True)
class Handoff:
    """A finite address port. Require one first match within rows slots.

    A missing date is the default query. hit=True selects the first
    occupied date. The caller proves the bound or adds a sentinel.
    """
    source: Exit
    rows: int
    skip: int = 0
    hit: bool = False
    prior: "Handoff | None" = None
    window: Window = Window()

    def __post_init__(self):
        require(isinstance(self.source, Exit) and natural(self.rows) and self.rows and
                natural(self.skip) and type(self.hit) is bool and
                self.window.permits(self.hit, 0, 0, 0), "Invalid handoff")
        if self.prior is not None:
            self.prior.check(self.source.program)

    def check(self, p):
        require(isinstance(p, Program) and len(p.slots) >= self.rows and
                all(isinstance(s, Pulse) for s in p.slots), "Insufficient split program")
        require(all(not s.expire for s in p.slots[:self.rows]), "Keep both markers")

    def plan(self):
        """Use the ordinary exit and direct pulse net. The adapter replaces the last gate."""
        result = first_free(*(self.source.date(k) for k, _ in self.source.bindings))
        return self.source.schedule(result, 0, Timing(12, self.window.width-12, 0))

    def select(self, register):
        """Logical oracle only. No address is an error in the preconditions."""
        p = self.source
        dates = {len(p.program.slots)-p.offset-register.holds[i] for _, i in p.bindings}
        result = next((j for j in range(self.rows) if ((j+self.skip in dates) == self.hit)), None)
        require(result is not None, "No selected address in the promised range")
        return result

    def pipeline(self):
        prev = () if self.prior is None else self.prior.pipeline()
        return prev+(self,)

    def choices(self):
        indices = []
        slot = None
        for step in self.pipeline():
            p = virtual(step.source.program, slot)
            slot = step.select(p.report())
            indices.append(slot)
        return tuple(indices)


def lookup(sites, rows):
    """Load a register from a selected row. No row is selected by the installer."""
    require(natural(sites) and sites and rows and
            all(natural(r) and r <= mask(sites) for r in rows), "Bad rows")
    return Program(sites, tuple(Slot(b=Quiet(mask(sites) ^ r)) for r in rows))


@dataclass(frozen=True)
class Directory:
    """At each address, one eligible bit per crew. Lowest eligible index wins."""
    crews: int
    eligible: tuple[int, ...]

    def __post_init__(self):
        require(natural(self.crews) and self.crews and type(self.eligible) is tuple and self.eligible and
                all(natural(r) and r <= mask(self.crews) for r in self.eligible),
                "One mask of available crews per address")

    def specialize(self, accept):
        """Use only when the complete table and the downstream mask are known together.

        Return a query mask indexed by job. None of the jobs, requests or
        actual selections are inputs to this transformation.
        """
        require(natural(accept) and accept <= mask(self.crews+1), "Unknown crew")
        result = 0
        for j, row in enumerate(self.eligible):
            crew = (row & -row).bit_length()-1 if row else self.crews
            result |= (accept >> crew & 1) << j
        return result

    def choose(self, job, *, window=Window()):
        require(len(self.eligible) == job.rows, "Directory does not fit this address port")
        n = self.crews+1
        # The last crew is a permanent fallback. Only eligible crews can
        # retire in the second window. All earlier pulses will be ignored.
        table = lookup(n, tuple(r | (1 << self.crews) for r in self.eligible))
        retire = Program(n, tuple(Slot(Vote(1 << j, 1 << j)) for j in range(n)))
        out = Exit(table+retire, tuple((f"crew{i}", i) for i in range(n)))
        return Handoff(out, n, skip=job.rows, hit=True, prior=job, window=window)


def query(rows, accept):
    """Test membership at a final reader, directly on A and B of each slot."""
    require(natural(rows) and rows and natural(accept) and accept <= mask(rows), "Bad query")
    p = Program(1, tuple(Slot(Vote(accept >> j & 1), sample=BOTH) for j in range(rows)))
    return p, "01"+"0"*(rows-1)
