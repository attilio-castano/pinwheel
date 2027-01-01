"""Address a participant by suppressing every other one.

A command can erase one set of incoming addresses and restore a
different, older address. The executable order agrees with Revival.Order.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .inhibition import Mask, Tape, charges, live, resolve
from .inhibition_raw import simulate


def targets(f):
    require(isinstance(f, tuple) and f and
            all(type(y) is int and 0 <= y < len(f) for y in f), "Invalid table")
    todo = dict.fromkeys(y for x, y in enumerate(f) if x != y)
    result = []
    while todo:
        y = f[result[-1]] if result and f[result[-1]] in todo else next(iter(todo))
        result.append(y)
        del todo[y]
    return tuple(result)


def cost(f):
    k = len({y for x, y in enumerate(f) if x != y})
    return k+2 if k else 0


def table(f, enable=True):
    """False disables just the first k commands. Everyone keeps their address."""
    order = targets(f)
    full = (1 << len(f))-1
    masks = []
    for j in range(cost(f)):
        restoring = 1 << order[j-2] if j >= 2 else 0
        erase = 0
        if j < len(order):
            erase = sum(1 << x for x, y in enumerate(f) if x != y and y == order[j])
        require(not erase & restoring, "Late erasure of a restored target")
        masks.append(Mask(erase | restoring, full ^ restoring, enable or j >= len(order)))
    return tuple(masks)


def step(live, q, op):
    """Live bitset for one bank, forgetting all phases and payments."""
    if not live or not op.strobe:
        return (1 << q)-1
    return live & ~op.drop if op.enable and live & op.offer else live


@dataclass(frozen=True)
class Sequence:
    q: int
    seed: int
    calls: tuple
    accept: int

    def __post_init__(self):
        require(type(self.q) is type(self.seed) is type(self.accept) is int and
                0 <= self.seed < self.q and 0 <= self.accept < 1 << self.q, "Address domain")
        require(type(self.calls) is tuple and all(
            type(on) is bool and len(f) == self.q for f, on in self.calls), "Call domain")
        for f, _ in self.calls:
            targets(f)

    def lower(self):
        ops = [Mask(1 << self.seed, (1 << self.q)-1-(1 << self.seed))]
        for f, on in self.calls:
            ops.extend(table(f, on))
        ops.append(Mask(self.accept, 0))
        return Tape(self.q, tuple(ops), (len(ops)-1,))

    def path(self):
        x = self.seed
        states = [x]
        for f, on in self.calls:
            if on:
                x = f[x]
            states.append(x)
        return tuple(states)

    def bill(self):
        """One credit from each member during initialization. Count only whole calls."""
        before = self.seed
        relays = [1]*self.q
        for f, on in self.calls:
            after = f[before] if on else before
            width = cost(f)
            if after != before:
                j = targets(f).index(after)+1
                relays[before] += j
                relays = [v+1 for v in relays]
                relays[after] += width-j-2
            else:
                relays[before] += width
            before = after
        relays[before] += 1  # nondestructive probe
        return tuple(relays)

    def verify(self):
        t = self.lower()
        answer = self.path()
        slots, = resolve(t)
        histories = [live(s.phase) for s in slots]
        k = 0
        for i, x in enumerate(answer):
            if i:
                k += cost(self.calls[i-1][0])
            require(histories[k] == 1 << x, "Wrong address after call")
        last = answer[-1]
        require(histories[-2:] == [1 << last, (1 << self.q)-1], "Test or blank changed")
        raw, = simulate(t)
        bill = self.bill()
        for i, (a, b) in enumerate(raw.dates):
            r, d = charges(slots, i)
            require(r == bill[i] and r+d == t.active+int(i != last), "Private charges")
            require((a-t.period-4)//4+(b-t.clear-4)//12 == t.active-int(i != last),
                    "Address from dates")
        moves = sum(x != y for x, y in zip(answer, answer[1:]))
        require(sum(bill) == self.q+t.active-1+(self.q-2)*moves, "Wrong transit bill")
        require(raw.exported == (self.accept >> last) & 1, "Predicate at wrong address")
        return t, raw
