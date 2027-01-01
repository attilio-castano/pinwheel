"""Priority and tied fields on one bus. Only the codebook is common knowledge."""
from dataclasses import dataclass
from functools import cached_property

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .inhibition import Mask, Tape, charges, live, resolve
from .inhibition_raw import simulate

# A zero-width result needs no vote. Limit actual tapes by the private TX length.
MAX_WIDTH = (MAX_BITS-7)//4


@dataclass(frozen=True)
class Book:
    fields: tuple       # Rows in increasing order of priority.
    separate: bool = False

    def __post_init__(self):
        require(type(self.fields) is tuple and self.fields and type(self.separate) is bool and
                all(type(b) is int and 0 <= b <= MAX_WIDTH for b in self.fields),
                "Invalid field widths")
        require(self.width <= MAX_WIDTH, "Too many priority slots")

    @cached_property
    def bases(self):
        if self.separate:
            size = max(self.fields)
            return tuple(i << size for i in range(len(self.fields)))
        rows = []
        end = 0
        for b in self.fields:
            q = 1 << b
            start = (end+q-1)//q*q
            rows.append(start)
            end = start+q
        return tuple(rows)

    @property
    def end(self):
        return self.bases[-1]+(1 << self.fields[-1])

    @property
    def width(self):
        if self.separate:
            return (len(self.fields)-1).bit_length()+max(self.fields)
        return (self.end-1).bit_length()

    def decode(self, number):
        require(type(number) is int and 0 <= number < (1 << self.width), "Answer out of range")
        for rank, (start, size) in enumerate(zip(self.bases, self.fields, strict=True)):
            if start <= number < start+(1 << size):
                return rank, number-start
        raise RuntimeError("Unassigned priority word")

    def sender(self, rank, value, *, compare_fields=False):
        """Return the two masks in MSB order from just this participant's data."""
        require(type(rank) is int and 0 <= rank < len(self.fields) and
                type(value) is int and 0 <= value < (1 << self.fields[rank]), "Invalid entry")
        number = self.bases[rank]+value
        return tuple((bool(number >> k & 1),
                      (compare_fields or k >= self.fields[rank]) and not (number >> k & 1))
                     for k in reversed(range(self.width)))

    def tape(self, entries, *, compare_fields=False):
        require(self.width and entries, "No data slots or no participants")
        senders = [self.sender(i, x, compare_fields=compare_fields) for i, x in entries]

        def slot(column):
            offer = sum(1 << i for i, (a, _) in enumerate(column) if a)
            drop = sum(1 << i for i, (_, d) in enumerate(column) if d)
            return Mask(offer, drop)

        return Tape(len(entries), tuple(slot(v) for v in zip(*senders, strict=True)),
                    tuple(range(self.width)))

    def check(self, entries):
        tape = self.tape(entries)
        slots, = resolve(tape)
        result = outcome(entries)
        top = self.bases[result[0]]
        word = int("".join(str(int(t.early)) for t in slots[:-1]), 2)
        require(self.decode(word) == result, "Highest priority and OR of tied fields")
        for i, (rank, _) in enumerate(entries):
            loss = (self.bases[rank] ^ top).bit_length()
            require(charges(slots, i) == (self.width-loss+int(loss > 0), loss),
                    "Private balances")
        for k, s in enumerate(slots[:-1]):
            left = self.width-1-k
            still = sum(1 << i for i, (rank, _) in enumerate(entries)
                        if self.bases[rank] >> left == top >> left)
            require(live(s.phase) == still, "Not all ties survived")
        return tape

    def guard(self, entries):
        tape = self.check(entries)
        row, = simulate(tape)
        expected = outcome(entries)
        high = self.bases[expected[0]]
        require(row.exported == (high+expected[1]).bit_count() % 2, "Policy on output bits")
        for (rank, _), (a, b) in zip(entries, row.dates, strict=True):
            charge = (self.bases[rank] ^ high).bit_length()
            require(a == tape.period+4*(charge-int(charge > 0))+4 and
                    b == tape.clear+12*(self.width-charge)+4, "Private fetch")
        return tape, row


def outcome(entries):
    top = max(i for i, _ in entries)
    merged = 0
    for i, value in entries:
        if i == top:
            merged |= value
    return top, merged
