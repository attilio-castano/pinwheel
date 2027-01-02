"""Raw-clock replay, independent of the slot recurrence. Verify every hit.

A port sees its own private low output. Detector taps on a two-bank
schedule are crossed. All nets resolve before any new pulse takes effect.
"""
from streaming_wire_cases import require

from .arbitration import PERIOD
from .arbitration_raw import Trial, pulse, send
from .inhibition import charges, resolve
from .overlap import events


class Contacts:
    def __init__(self, tape):
        self.tape = tape
        self.y = tuple(send(tape.private(i), 1, 2)[2:]+b"\1"*(tape.close-tape.clear)
                       for i in range(tape.teams))
        self.s = send(tape.strobe, 2, 9, clock=True)+b"\4"*(tape.close-tape.period)
        gate = send(tape.request, 1, 2)[2:]
        self.gate = gate+bytes(tape.close-len(gate))
        self.det = [bytearray(tape.close) for _ in self.y]
        self.rel = [bytearray(tape.close) for _ in self.y]
        self.bus = bytearray(tape.close)
        self.votes = [[] for _ in self.y]
        self.mute = [[] for _ in self.y]

    def advance(self, t, heard):
        high = not (self.s[t] & 3 or self.gate[t])
        credits = self.tape.active+1
        for i, y in enumerate(self.y):
            if self.det[i][t] or y[t]:
                hits = self.mute[i]
                if heard and len(hits) < credits and (not hits or t >= hits[-1]+PERIOD):
                    pulse(t, PERIOD, hits, self.det[i], credits)
            elif high:
                hits = self.votes[i]
                if len(hits) < credits and (not hits or t >= hits[-1]+4):
                    pulse(t, 4, hits, self.rel[i], credits)

    def read(self, slots, budget):
        c = self.tape
        require(self.bus[:c.period] == b"".join(s.wave() for s in slots), "Wrong raw bus")
        dates = []
        for i, (rs, ds) in enumerate(zip(self.votes, self.mute, strict=True)):
            r, d = charges(slots, i)
            a = c.period+4*(c.active-r)+4
            b = c.clear+PERIOD*(c.active-d)+4
            raw_r = [j*PERIOD+s.votes[i]-1 for j, s in enumerate(slots) if s.votes[i]]
            raw_d = [j*PERIOD+s.phase[i] for j, s in enumerate(slots) if s.phase[i]]
            require(rs == raw_r+list(range(c.period, a, 4)), "Wrong relay charge")
            require(ds == raw_d+list(range(c.clear, b, PERIOD)), "Wrong detector charge")
            dates.append((a, b))
        select = b"\3"*2+send(c.select, 2, 1, clock=True, mask_low=True)
        select += bytes(c.close-len(select))
        ready = bytes(not s and bit for s, bit in zip(select, self.bus, strict=True))
        hits = events(ready, 1, 4, budget+1)
        sample = hits[-1]+5
        count = sum(self.bus[j*PERIOD+4] for j in c.reads)
        require(sample == c.period+7+4*(budget-count), "Wrong read date")
        table = "".join(str(x % 2) for x in range(budget, -1, -1))
        answer = 1-send(table, 1, 2)[sample-c.period-7]
        require(answer == count % 2, "Wrong table bit")
        return Trial(self.y, tuple(map(bytes, self.rel)), tuple(map(bytes, self.det)),
                     bytes(self.bus), self.s, tuple(dates), select, hits, table,
                     sample, count % 2, answer)


def simulate(*tapes):
    """Return per-bank trials. With two banks a single chosen position is monitored."""
    rows = resolve(*tapes)
    require(tapes[0].count and (len(tapes) == 1 or
            tapes[0].count == 1 and tapes[0].reads == tapes[1].reads), "Invalid reader selection")
    banks = [Contacts(t) for t in tapes]
    for t in range(tapes[0].close):
        for bank in banks:
            bank.bus[t] = bool(bank.s[t] & 4) or any(wave[t] for wave in bank.rel)
        for i, bank in enumerate(banks):
            bank.advance(t, banks[-1-i].bus[t])
    budget = max(t.count for t in tapes)
    return tuple(b.read(row, budget) for b, row in zip(banks, rows, strict=True))
