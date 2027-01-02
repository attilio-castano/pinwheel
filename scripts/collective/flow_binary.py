"""One fixed bit per site, with either programmable or periodic renewal.

    bank = Clock(3)
    block = bank.gate(0, 0b110, 9)  # toggle 0 if neither other bit is present
    p = bank.load(0) + block + bank.observe(1)
    assert p.report().count == 0    # selected votes are active low
    tape = p.split("10")

Use compile() for instructions sharing one flag and + for independent
register operations. All table inputs are for the offline compiler.
Only load varies with the actual input. See FlowBinaryTable,
FlowPeriodicDevice and docs/research/collective-core.md.
"""

from dataclasses import dataclass

from streaming_wire_cases import require

from .flow import A, B, Program, Pulse, Vote, natural
from .flow_four import bits, group, member
from .flow_rows import walk


def _site(bit):
    return bit.bit_length()-1


@dataclass(frozen=True)
class Binary:
    """Set bits offer and listen late, clear bits offer and listen early."""
    n: int

    def __post_init__(self):
        group(self.n)

    @property
    def u(self):
        return group(self.n)

    def _check(self, m):
        require(natural(m) and m <= self.u, "Bad mask")

    def _emit(self, side, m, *, private=False, observe=False):
        self._check(m)
        a = self.u ^ m
        # Only the fixed program can declare silence. The input never can.
        early = Vote(a, a) if private or a else None
        late = Vote(m, m) if private or m else None
        return Pulse(early, late, expire=side ^ (A | B), sample=B if observe else 0)

    def load(self, x):
        return Program(self.n, (self._emit(A, x, private=True), self._emit(A, 0)))

    def _program(self, word):
        return Program(self.n, tuple(self._emit(side, m) for side, m in word))

    def _test(self, bit):
        return (B, 0), (A, bit), (A, self.u), (B, self.u ^ bit)

    def observe(self, m):
        """One active-low bit. A larger group can use Clock.observe()."""
        self._check(m)
        require(m.bit_count() == 1, "Select one bit")
        word = ((A, self.u),) + self._test(m) + ((A, 0),)
        return Program(self.n, tuple(self._emit(side, y, observe=(k == 2))
                                     for k, (side, y) in enumerate(word)))

    def _flip(self, bit):
        return (A, bit), (B, self.u ^ bit)

    def _edge(self, bit, merge):
        head = ((A, self.u),)
        tail = ((A, 0),)
        half = tuple(k for j in bits(self.u ^ bit) for k in self._test(j)) + self._flip(bit)
        if merge:
            turn = head + ((B, 0),) + self._flip(bit) + tail
            return head + half + tail + turn
        return head + half + half + tail

    def _control(self, src, bit):
        trim = (A, src), (A, self.u), (B, self.u ^ bit ^ src)
        return (((A, self.u), (B, 0)) + self._flip(bit) + trim*2 +
                ((B, 0), (B, bit), (A, 0)))

    def control(self, j, i):
        """Toggle site i if site j is present."""
        require(j != i, "Target must be outside the control group")
        return self._program(self._control(member(self.n, j), member(self.n, i)))

    def _center(self, d, merge):
        if not d:
            return ()
        pivot, *rest = bits(d)
        shift = tuple(k for j in rest for k in self._control(pivot, j))
        return shift + self._edge(pivot, merge) + shift

    def _walk(self, values):
        for op in walk(self.n, values):
            yield from self._center(op.b, op.merge)

    def table(self, values):
        return self._program(self._walk(values))


@dataclass(frozen=True)
class Write:
    """Clear these sites, then add those sites. Add wins on overlap."""
    clear: int = 0
    add: int = 0

    def __post_init__(self):
        require(natural(self.clear) and natural(self.add), "Bad write")

    def apply(self, x):
        return (x & ~self.clear) | self.add


@dataclass(frozen=True)
class Instruction:
    """The flag starts true. Each instruction replaces it by its selector."""
    site: int | None
    yes: Write = Write()
    no: Write = Write()
    sample: bool = False

    def __post_init__(self):
        require((self.site is None or natural(self.site)) and type(self.sample) is bool and
                isinstance(self.yes, Write) and isinstance(self.no, Write), "Bad instruction")

    def apply(self, x, flag):
        q = self.site is None or not flag or bool(x >> self.site & 1)
        return (self.yes if q else self.no).apply(x), q

    def lower(self, n):
        """Inside a program the cut is rotated by four slots."""
        u = group(n)
        i = 0 if self.site is None else member(n, self.site)
        require((self.yes.clear | self.no.clear | self.yes.add | self.no.add) <= u,
                "Write outside the roster")
        return ((A, i), (A, u ^ self.yes.clear), (B, u & ~(i | self.no.clear)),
                (B, self.yes.add), (B, self.no.add))


def branch(s, yes=Write(), no=Write(), *, sample=False):
    """Return instructions for q = (not flag) or any(s). Test the original roster."""
    require(natural(s) and s, "Select at least one site")
    j, *others = map(_site, bits(s))
    first = tuple(Instruction(i) for k in others for i in (k, j))
    return first + (Instruction(j, yes, no, sample),)


def lookup(s, t, out, values, *, feedback=False):
    """Write the chosen mask on out. Index = any(s) + 2*any(t).

    With explicit feedback the second test reads the provisional write
    values[any(s) + 2]. Without feedback we require t untouched.
    """
    require(natural(t) and natural(out) and type(feedback) is bool and
            (feedback or not t & out), "Second group would see the first write")
    require(len(values) == 4 and all(natural(x) and not x & ~out for x in values),
            "Supply four masks within the output")
    w = [Write(out, x) for x in values]
    return branch(s, w[3], w[2]) + branch(t, no=w[1]) + branch(t, no=w[0])


def logic(i, sources, truth):
    """Update i with bit x[i] + 2*any(sources) of the 4-bit truth table."""
    require(natural(i) and natural(sources) and natural(truth) and truth < 16, "Bad gate")
    target = 1 << i
    w = tuple(target if truth >> k & 1 else 0 for k in range(4))
    if not sources:
        return branch(target, Write(target, w[1]), Write(target, w[0]))
    return lookup(target, sources, target, w)


class Clock(Binary):
    """Every complete frame renews A B B B A. Only site masks change."""

    def load(self, x):
        head = self._emit(A, x, private=True)
        return Program(self.n, (head,) + (self._emit(B, 0),)*3 + (self._emit(A, 0),))

    def _code(self, instructions):
        yield A, self.u
        yield from ((B, 0),)*3
        for u in instructions:
            yield from u.lower(self.n)
        yield A, 0

    def compile(self, instructions):
        """Compile one instruction stream. Select any internal decisions."""
        steps = tuple(instructions)
        require(all(isinstance(i, Instruction) for i in steps), "Unknown instruction")
        taps = {4+5*k for k, op in enumerate(steps) if op.sample}
        return Program(self.n, tuple(self._emit(side, m, observe=k in taps)
                                     for k, (side, m) in enumerate(self._code(steps))))

    def gate(self, i, sources, truth):
        member(self.n, i)
        self._check(sources)
        return self.compile(logic(i, sources, truth))

    def _control(self, src, bit):
        return tuple(self._code(logic(_site(bit), src, 6)))

    def _edge(self, bit, merge):
        rule = 11 if merge else 9
        return tuple(self._code(logic(_site(bit), self.u ^ bit, rule)))

    def observe(self, m):
        self._check(m)
        return self.compile(branch(m, sample=True))

    @property
    def limit(self):
        """Worst-case complete frames for the body. No claim of capacity."""
        return (4 if self.n == 1 else 24*(self.n-1)) << self.n

    def table(self, values, *, frames=None):
        """Optional fixed duration, e.g. frames=bank.limit for all maps."""
        w = tuple(self._walk(values))
        if frames is not None:
            require(natural(frames) and 5*frames >= len(w), "Table exceeds frame budget")
            w += tuple(self._code(())) * (frames - len(w)//5)
        return self._program(w)
