"""A joint calendar from two exclusive tests. Bin order is both, B, A, neither.

Each pool resolves by unanimity, one TX bit per member per slot.
Only two stop times and public parameters enter Layout.read().
"""
from dataclasses import dataclass

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .counting import width
from .runs import common


def census(left, right):
    """Independent reference on the private calendars, ignoring all timing."""
    require(left and right, "Both pools must be represented")
    width((*left, *right))
    counts = [0]*4
    for a, b in zip(common(left), common(right), strict=True):
        counts[int(a == "0")+2*int(b == "0")] += 1
    return tuple(counts)


@dataclass(frozen=True)
class Layout:
    n: int
    short: bool = True
    stride: int = 4

    def __post_init__(self):
        require(type(self.n) is int and self.n >= 2, "Minimum side strength is two")
        require(type(self.short) is bool and type(self.stride) is int and
                (self.stride == 4 or self.stride == 5 and not self.short), "Unknown rhythm")
        require(all(1 <= t <= 256 for lengths in self.phases for t in lengths),
                "Unencodable pulse durations")

    @property
    def phases(self):
        """(LOW, HIGH) of A and B, excluding the one parked clock."""
        if self.short:
            a = 4*self.n+2, 4*self.n-6
            b = 4*self.n-2, 4*self.n-2
        else:
            p = self.stride
            a = p*(self.n+1)-3, 2
            b = p-1, p*self.n
        return a, b

    @property
    def period(self):
        a, b = self.phases
        require(sum(a) == sum(b), "Slot width differs between pools")
        return sum(a)+1

    @property
    def alias(self):
        return 2*self.n*self.n-1 if self.short else self.n*(self.n+1)

    @property
    def capacity(self):
        return min(self.alias-1, (MAX_BITS-1)//(self.n+1))

    def credits(self, slots):
        require(type(slots) is int and 1 <= slots <= self.capacity, "Slot count exceeds capacity")
        return (self.n+1)*slots+1, self.n*slots+1

    def bills(self, bins):
        h, b, a, _ = bins
        c, e = (self.n, self.n-1) if self.short else (1, 1)
        return (self.n+1)*a+c*h, self.n*b+e*h

    def unpack(self, slots, c, e):
        """Signed arithmetic, valid through the last slot before the first alias."""
        require(0 <= slots < self.alias and min(c, e) >= 0, "Outside decoder range")
        n = self.n
        if self.short:
            diff, singles = divmod(2*n*e-2*(n-1)*c, self.alias)
            b, a = (singles+diff)//2, (singles-diff)//2
            h = c-e+n*b-(n+1)*a
        else:
            h = (c+(n+1)*(e-c)) % self.alias
            a, b = (c-h)//(n+1), (e-h)//n
        result = h, b, a, slots-h-b-a
        require(min(result) >= 0 and self.bills(result) == (c, e), "Impossible histogram")
        return result

    def stops(self, bins, lag=0, cable=0):
        """Post-edge BUSY falls relative to the common end of the input slots."""
        u, v = self.credits(sum(bins))
        left, right = self.bills(bins)
        c = lag + self.stride*(u-left)
        return c, c+5+cable+self.stride*(v-right)

    def read(self, slots, c, e):
        """Decode using only the nominal origin, without the actual launch delays."""
        u, v = self.credits(slots)
        left, right = c//self.stride, (e-c-5)//self.stride
        require(min(left, right) > 0, "Early completion")
        return self.unpack(slots, u-left, v-right)

    def deadline(self, slots):
        # Allow one late offer and up to a full stride of cable delay on each return.
        return 10+self.stride*(sum(self.credits(slots))+2)


def lead(layout, ticks, role, row, lag):
    """Resolved level of one member's paired sinks, from the first possible TX tick."""
    low, high = layout.phases[role]
    open_slot = (bytes(low) + b"\1"*high if role else b"\1"*low + bytes(high)) + b"\0"
    body = b"".join(open_slot if bit == "1" else bytes(layout.period) for bit in row)
    return bytes(lag)+body+b"\1"*(ticks-lag-len(body))


def events(line, state, stride, count):
    """Earliest raw sample meeting the guard after each refractory period."""
    start = 0
    times = []
    for _ in range(count):
        hit = line.find(state, start)
        require(hit >= start, "Missing final pulse")
        times.append(hit)
        start = hit+stride
    return times


@dataclass(frozen=True)
class Prediction:
    raw: bytes
    hits: tuple
    falls: tuple
    switch: int
    halt: int
    origin: int


def predict(layout, left, right, lags, reader="B", cables=(0, 0)):
    """Build the entire bus without using the bill, stop or decoder formulas.

    Holding B any longer cannot change C's stop. Schedule it first,
    then switch A and B at the first opportunity seen by the reader.
    """
    slots = width((*left, *right))
    u, v = layout.credits(slots)
    require(left and right and reader in ("A", "B"), "Missing participant")
    require(len(lags) == len(left)+len(right) and min(lags) >= 0 and max(lags) <= 1, "Offer delays")
    p = layout.stride
    require(len(cables) == 2 and all(0 <= x <= p for x in cables), "Completion delays")
    origin = slots*layout.period
    ticks = origin + layout.deadline(slots)+1
    a = b = (1 << (8*ticks))-1
    for i, (row, lag) in enumerate(zip((*left, *right), lags, strict=True)):
        role = i >= len(left)
        levels = int.from_bytes(lead(layout, ticks, role, row, lag), "little")
        if role:
            b &= levels
        else:
            a &= levels
    # Once its stream ends the reader sinks B during the first drive-wait.
    park = origin + lags[0 if reader == "A" else len(left)]
    b &= (1 << (8*park))-1
    raw = bytearray((a | (b << 1)).to_bytes(ticks, "little"))
    c_ticks = events(raw, 1, p, u)
    c = c_ticks[-1]+p
    switch = c+5+cables[0]
    require(c_ticks[-1] >= origin and switch > park, "C finished during input")
    raw[switch:] = b"\2"*(ticks-switch)
    e_ticks = events(raw, 2, p, v)
    e = e_ticks[-1]+p
    done = e+4+cables[1]
    require(e_ticks[-1] >= switch and done < ticks, "E missed the second wait")
    raw[done+1:] = b"\3"*(ticks-done-1)
    return Prediction(bytes(raw), (c_ticks, e_ticks), (c, e), switch, done, origin)
