"""Tick-level feedback on the proposed wired nets, independent of integer order."""
from dataclasses import dataclass

from streaming_wire_cases import require

from .arbitration import PERIOD, play, stop_dates
from .overlap import events


def send(word, low, high, *, clock=False, mask_low=False):
    """Pre-edge enables of the TX-only cells. Sinks only."""
    border = bytes([int(clock)+2*int(mask_low)])
    phases = bytes([2*int(mask_low)])*low+bytes([2*int(clock and not mask_low)])*high
    zero = bytes(v+1 for v in phases)+border
    one = phases+border
    return b"".join(one if b == "1" else zero for b in word)


@dataclass(frozen=True)
class Trial:
    private: tuple
    relay: tuple
    detector: tuple
    broadcast: bytes
    schedule: bytes
    dates: tuple
    strobe: bytes
    hits: tuple
    table: str
    sample: int
    expected: int
    exported: int


def pulse(t, width, hits, target, credits):
    hits.append(t)
    # Last boundary goes to fetch, not another LOW.
    stop = t+5 if len(hits) == credits else t+width+2
    target[t+4:stop] = b"\1"*(stop-t-4)


def turn(c):
    """Only the sample wires, integer credit counts and four/12 tick refractory times."""
    private = tuple(send(c.private(i), 1, 2)[2:]+b"\1"*(c.close-c.clear)
                    for i in range(c.teams))
    strobe = send(c.strobe, 2, 9, clock=True)+b"\4"*(c.close-c.period)
    detector = [bytearray(c.close) for _ in private]
    relay = [bytearray(c.close) for _ in private]
    bus = bytearray(c.close)
    votes = [[] for _ in private]
    mute = [[] for _ in private]
    credits = c.active+1
    for t, clk in enumerate(strobe):
        # Only the relay's pulses and the clock's idle pad can assert B.
        bus[t] = int(bool(clk & 4) or any(wave[t] for wave in relay))
        for i, offer in enumerate(private):
            down = detector[i][t] or offer[t]
            if not down and not clk & 3:
                line = votes[i]
                if len(line) < credits and (not line or t >= line[-1]+4):
                    pulse(t, 4, line, relay[i], credits)
            if down and bus[t]:
                line = mute[i]
                if len(line) < credits and (not line or t >= line[-1]+PERIOD):
                    pulse(t, PERIOD, line, detector[i], credits)
    require(all(len(row) == credits for row in votes+mute), "A guard did not finish")
    return (private, tuple(map(bytes, relay)), tuple(map(bytes, detector)), bytes(bus), strobe,
            tuple(zip(votes, mute, strict=True)))


def table(c):
    return "".join(str(x % 2) for x in range(c.count, -1, -1))


def measure(c, shift=0, *, wrong=False):
    """All timings are raw and relative to nominal t. Shift moves the local sample clock."""
    require(shift in (0, 1, 2), "Unknown service window")
    private, relay, detector, bus, schedule, actions = turn(c)
    slots = play(c)
    require(bus[:c.period] == b"".join(s.wave() for s in slots), "Raw bus prediction")
    width = c.width+bool(c.flags)
    lowbits = tuple((j*(width+1)+width-1)*PERIOD for j in range(c.count))
    require(tuple(bus[t+4] for t in lowbits) == c.replies, "Wrong winning payload")
    if c.flags:
        require(tuple(bus[t+6] for t in lowbits) == c.opposed, "Wrong opposing votes")
    for j, row in enumerate(c.maxima):
        start = j*(width+1)*PERIOD
        bits = bus[start+4:start+c.width*PERIOD:PERIOD]
        require(int("".join(map(str, bits)), 2) == row,
                "Wrong maximum")
    dates = stop_dates(c, slots)
    for i, ((rs, ds), (a, b)) in enumerate(zip(actions, dates, strict=True)):
        raw_r = [j*PERIOD+s.votes[i]-1 for j, s in enumerate(slots) if s.votes[i]]
        raw_d = [j*PERIOD+s.phase[i] for j, s in enumerate(slots) if s.phase[i]]
        require(rs == raw_r+list(range(c.period, a, 4)), "Unexpected relay timing")
        require(ds == raw_d+list(range(c.clear, b, PERIOD)), "Unexpected detector timing")
    # Masked one-tick high on the other RX clock, then constant high.
    select = b"\3"*(2+shift)+send(c.select, 2, 1, clock=True, mask_low=True)
    select += bytes(c.close-len(select))
    matches = bytes(int(not s and bit) for s, bit in zip(select, bus, strict=True))
    hits = events(matches, 1, 4, c.count+1)
    sample = hits[-1]+5
    count = sum(bus[t+4+shift] for t in lowbits)
    require(sample == c.period+7+shift+4*(c.count-count), "Readout timing error")
    # Table data use one for release, zero for a veto.
    export = 1-send(table(c), 1, 2)[sample-c.period-7]
    answer = sum(c.replies) % 2
    require((export != answer) == wrong, "Unexpected parity error")
    return Trial(private, relay, detector, bus, schedule, dates, select, hits, table(c),
                 sample, answer, export)
