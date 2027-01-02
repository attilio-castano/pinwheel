"""Turn detector credits from a split program into inputs to a date network.

    src = Exit(p, (("a", 0), ("b", 1)))
    s = src.schedule(first_free(src.date("a"), src.date("b")), target=2)
    fixed = install(s, {}, source=src)

All site numbers are local to p. This output replaces the sum and policy
readout. No controller computes labels, restarts a detector or waits for a
data-dependent completion. Use reference() only for checking a finished run.
"""
from dataclasses import dataclass, replace

from streaming_wire_cases import require

from . import bank, duplex_install, duplex_raw
from .bank import Tap
from .contacts import Script
from .duplex_install import ORIGIN
from .feedback_pins import START
from .flow import Program, natural
from .flow_date_clock import Schedule, Timing
from .flow_date_emit import emit
from .flow_date_install import Prefix
from .flow_dates import Date
from .lanes import TAG
from .contacts import Script


@dataclass(frozen=True)
class Exit:
    program: Program
    bindings: tuple[tuple[str, int], ...]
    offset: int = 0

    def __post_init__(self):
        p = self.program
        require(isinstance(p, Program) and not p.questions, "Use an unmetered program")
        require(type(self.bindings) is tuple and self.bindings and
                len(dict(self.bindings)) == len(set(i for _, i in self.bindings)) ==
                len(self.bindings) and all(type(k) is str and k and natural(i) and i < p.sites
                                           for k, i in self.bindings), "Bad detector names or sites")
        require(natural(self.offset) and self.offset <= len(p.slots), "Invalid date offset")
        selected = sum(1 << i for _, i in self.bindings)
        for op in p.slots[:self.offset]:
            require(all(not v or not v.listeners & selected for v in (op.a, op.b)),
                    "First remove the offset slots from the listening schedule")

    @property
    def tape(self):
        return self.program.split("0")

    @property
    def base(self):
        return ORIGIN+self.tape.clear+5+12*self.offset

    def date(self, name):
        require(name in dict(self.bindings), "Unknown detector")
        return Date(name, len(self.program.slots)-self.offset)

    def schedule(self, result, target, clock=Timing(), *, reuse=True):
        s = Schedule(clock.layout(result, reuse=reuse), target, clock, self.base)
        self.leaves(s)
        return s

    def leaves(self, s):
        require(s.base == self.base and s.clock.period == 12, "Misaligned detector dates")
        names = dict(self.bindings)
        found = {}
        for j, u in enumerate(s.units):
            if isinstance(u.term, Date) and u.term.name in names:
                i = names[u.term.name]
                require(i not in found and u.level == 0 and u.outputs <= 2,
                        "Need one detector at the original time with at most two outputs")
                require(u.term == self.date(u.term.name), "Wrong detector bound")
                found[i] = j
        require(found.keys() == set(names.values()), "Unconnected detector")
        return found

    def prepare(self, s):
        """Project away the meter and its peripherals. Extend selected detector images."""
        found = self.leaves(s)
        t = self.tape
        full = duplex_install.install(t)
        q, n = t.teams, t.active
        base = q+2
        keep = list(range(base))+list(range(base+1, base+1+2*q))
        rename = {j: i for i, j in enumerate(keep)}

        def adjust(wire):
            return tuple(replace(x, chip=rename[x.chip]) for x in wire)

        wires = tuple(tuple(map(adjust, full.wires[j])) for j in keep)
        images = [full.images[j] for j in keep]
        provided = []
        for i, j in found.items():
            k = base+q+i
            hold = duplex_install.detector()
            require(images[k] == Script(hold).compile(), "Expected the original detector")
            images[k] = Script(hold, *emit(s.clock, s.units[j].offsets, 1)).compile()
            provided.append((j, Tap(k, 1)))

        plans = bank.plans(images)
        words = full.words[:base]
        bank.launch(plans, list(map(len, words))+[n+1]*(2*q), 0)
        for plan, word, start in zip(plans[:base], words, full.times[:base], strict=True):
            bank.supply(plan, TAG, 0, word, 4, skew=start-START)
        return Prefix(tuple(images), wires, (1,)*base+(2,)*(2*q), tuple(plans),
                      tuple(provided), ORIGIN+t.close, sum(map(len, words)), base, 2)

    def reference(self, s):
        """The old (unextended) detector stops one tick before its new pulse."""
        t = self.tape
        trace = duplex_raw.simulate(t)
        bills = self.program.check(t, trace, "0")
        labels = {name: t.active-self.offset-bills.holds[i] for name, i in self.bindings}
        starts = {j: ORIGIN+trace.dates[i][1]+1 for i, j in self.leaves(s).items()}
        return trace, bills, labels, starts
