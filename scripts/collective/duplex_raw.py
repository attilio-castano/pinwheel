"""Replay every raw-clock test with actual fast TX phases and independent guard queues.

No eligibility flags or projected answers are used when driving a wire.
A mismatch at the slot interface is retained as an experimental control.
"""

from dataclasses import dataclass

from streaming_wire_cases import require

from .arbitration import PERIOD
from .arbitration_raw import pulse, send
from .overlap import events


def motion(word, gate=False):
    return send(word, 1, 2, clock=gate)


def sample(word, length, *, gate=False, offset=0, delay=0, idle=0):
    """Pre-edge fast tick 2t+1 drives guard tick t. Delay is in fast ticks."""
    raw = bytes([int(gate)])*(2*offset+delay)+motion(word, gate)
    require(len(raw) <= 2*length, "Short TX window")
    return bytes(x & 1 for x in raw[1::2])+bytes([idle])*(length-len(raw)//2)


@dataclass(frozen=True)
class Trace:
    private: tuple
    relay: tuple
    detector: tuple
    bus: bytes
    strobe: bytes
    select: bytes
    votes: tuple
    mute: tuple
    hits: tuple
    sample: int
    answer: int

    @property
    def dates(self):
        return tuple((a[-1]+4, b[-1]+4) for a, b in zip(self.votes, self.mute, strict=True))

    def check(self, tape, marker_lag=0):
        slots = tuple(tape.run())
        t = tape.period
        require(b"".join(s.wave() for s in slots) == self.bus[:t], "Public slot wave")
        n = tape.active
        for i, (rs, ds) in enumerate(zip(self.votes, self.mute, strict=True)):
            bit = 1 << i
            a = [j*PERIOD+(0 if s.left & bit else 2) for j, s in enumerate(slots)
                 if (s.left | s.right) & bit]
            b = [j*PERIOD+s.phase[i] for j, s in enumerate(slots) if s.phase[i]]
            require(tuple(a+list(range(t, t+4*(n-len(a))+1, 4))) == rs, "Relay credits")
            e = tape.clear
            require(tuple(b+list(range(e, e+PERIOD*(n-len(b))+1, PERIOD))) == ds,
                    "Detector credits")
        require(not any(self.bus[t+2:t+4*n+3:4]), "Interleaved drain busy")
        count = tape.total(slots)
        require(self.sample == t+7+4*count+marker_lag and self.answer == int(tape.table[count]),
                "Wrong policy bit or address")
        return count


def simulate(c, *, y_delay=0, x_delay=0, marker_lag=0, table_lag=0, extra=None):
    require(all(type(d) is int and d in (0, 1, 2)
                for d in (y_delay, x_delay, marker_lag, table_lag)), "Unknown delay")
    length, q = c.close, c.teams
    if extra is None:
        extra = bytes(length)
    require(type(extra) is bytes and len(extra) == length and not (set(extra)-{0, 1}),
            "Unexpected external drive on the bus")
    private = tuple(sample(c.private(i), length, delay=y_delay, idle=1) for i in range(q))
    strobe = sample(c.strobe, length, gate=True)
    marker = sample(c.marker, length, offset=1, idle=1)
    select = sample(c.measure, length, gate=True, delay=x_delay)
    relay = [bytearray(length) for _ in private]
    detector = [bytearray(length) for _ in private]
    votes, mute = [[] for _ in private], [[] for _ in private]
    bus = bytearray(length)
    budget = c.active+1
    for t in range(length):
        bus[t] = marker[t] or extra[t] or any(r[t] for r in relay)
        for i, y in enumerate(private):
            if y[t] or detector[i][t]:
                if bus[t] and len(mute[i]) < budget and (not mute[i] or t >= mute[i][-1]+PERIOD):
                    pulse(t, PERIOD, mute[i], detector[i], budget)
            elif not strobe[t] and len(votes[i]) < budget and (not votes[i] or t >= votes[i][-1]+4):
                pulse(t, 4, votes[i], relay[i], budget)
    ready = bytes(not a and not b for a, b in zip(bus, select, strict=True))
    hits = tuple(events(ready, 1, 4, budget))
    raw = hits[-1]+5+marker_lag
    table = bytes(c.period+6+table_lag)+send(c.table, 1, 2)
    require(raw < length and all(len(h) == budget for h in votes+mute), "Unfinished drain")
    answer = 1-table[raw] if raw < len(table) else 1
    return Trace(private, tuple(map(bytes, relay)), tuple(map(bytes, detector)), bytes(bus),
                 strobe, select, tuple(map(tuple, votes)), tuple(map(tuple, mute)), hits, raw,
                 answer)
