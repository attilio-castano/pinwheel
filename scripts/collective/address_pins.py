"""The falling edge of the counter opens a second line for one RX bit.

The data drivers have no connection to the team nets. A view of one
script, including its START tick, suffices to generate each waveform.
All times below are after the common upload, in pre-edge ticks.
"""
from dataclasses import dataclass, replace
from random import Random

from streaming_ready_compile import Cell, Guard
from streaming_transport import MAX_BITS, decode_response
from streaming_wire_cases import require

from . import bank, team_pins, timed_pins, veto_pins
from .guard_array import stream
from .lanes import TAG, inspect
from .programs import binary
from .team_pins import Grid, Pulse


@dataclass(frozen=True)
class Table:
    values: tuple[bool, ...]
    sources: tuple[Pulse, ...]
    deadline: int

    def __and__(self, other):
        return Table(tuple(a and b for a, b in zip(self.values, other.values, strict=True)),
                     self.sources+other.sources, max(self.deadline, other.deadline))


def slots(g, values):
    require(len(values) == g.plans+1 and all(type(b) is bool for b in values), "Label count")
    return tuple(values)


def private(g, values):
    """One owner for each possible score. Move a pulse out of range for approval."""
    v = slots(g, values)
    return Table(v, tuple(Pulse(g.tail-10 if b else g.tail+g.stride*j+4)
                          for j, b in enumerate(v)), g.tail+g.stride*g.plans+7)


def runs(g, values):
    """Compile a known table. The number and sizes of these devices reveal its shape."""
    v = slots(g, values)
    start, sources = None, []
    for j, high in enumerate(v+(True,)):
        if not high and start is None:
            start = j
        if high and start is not None:
            sources.append(Pulse(g.tail+g.stride*start+2, j-start, g.stride-2))
            start = None
    return Table(v, tuple(sources), g.tail+(g.plans+1)*g.stride+2)


def limits(g, minimum, end):
    """Require minimum <= score < end. Either endpoint can move independently."""
    n, r = g.plans+1, g.stride
    require(all(type(v) is int and 0 <= v <= n for v in (minimum, end)), "Endpoint")
    first = Pulse(g.tail+2+(minimum-n)*r, n, r-2)
    last = Pulse(g.tail+2+end*r, n, r-2)
    return Table(tuple(minimum <= j < end for j in range(n)), (first, last), g.tail+2+2*n*r)


def batch(g, size, remainder):
    """No division on the receiver. One period covers size addresses."""
    r = g.stride
    require(type(size) is int and size >= 2 and type(remainder) is int and
            0 <= remainder < size and (size-1)*r <= 257, "Batch duration or offset")
    offset = size-1-remainder
    period = size*r
    count = 1+(g.plans+size-1)//size
    start = g.tail+3-offset*r
    require(start >= 92, "Too early for START")
    pulse = Pulse(start, count, (size-1)*r-1, r, vote=False)
    return Table(tuple(j % size == remainder for j in range(g.plans+1)), (pulse,),
                 g.tail+3+count*period)


def check_sources(table):
    require(all(p.start >= 92 and p.end <= table.deadline and 1 <= p.count <= MAX_BITS and
                1 <= p.low <= 256 and 1 <= p.high <= 256 for p in table.sources),
            "Source limits")


@dataclass
class Prediction:
    pins: list[bytearray]
    stops: list[int]
    events: list[list[int]]
    at: int
    bit: bool


class Board:
    """Use the existing team layout, append the listener and then the table."""
    def __init__(self, grid, word, table, mode):
        g = grid
        self.grid, self.word, self.table, self.mode = g, word, table, mode
        slots(g, table.values)
        check_sources(table)
        control = mode in ("edge", "beyond")
        self.base = team_pins.Board(g, word, "late" if control else mode)
        self.reader = len(self.base.wires)
        rng = Random(mode)

        def lag():
            return rng.randrange(2) if type(mode) is int else int(mode == "late")

        data = tuple(bank.Tap(i+self.reader+1, 0, lag()) for i in range(len(table.sources)))
        held = (bank.Tap(0, 1, (1+int(mode == "beyond")) if control else lag()),)
        self.wires = self.base.wires+[(data, held)]+[((), ())]*len(data)
        self.nets = veto_pins.disconnected(self.wires)
        self.last = max(self.base.last+7, table.deadline)
        self.release = self.last+160
        self.base.release = self.release

    def program(self):
        ports, hosts = self.base.program()
        f = self.base.guards[0]
        ports[0] = stream(Cell(low_cycles=f.low, low_enabled=7, high_enabled=2), Guard(3, 3))
        extra = [stream(Cell(receive=True), Guard(2, 2))]+[x.port() for x in self.table.sources]
        rx, *sources = bank.plans(extra)
        bank.launch([rx], [1], self.grid.tail+1-90)
        bank.close(rx, TAG, self.release, 1)
        for pulse, h in zip(self.table.sources, sources, strict=True):
            bank.launch([h], [pulse.count], pulse.start-92)
            require(h.end <= self.release, "Service overflow")
            bank.close(h, TAG, self.release)
        return ports+extra, hosts+[rx]+sources

    def predict(self, length):
        g = self.grid
        require(self.base.wires == self.wires[:self.reader], "Team tap configuration changed")
        pins, events, stops, _ = self.base.predict(length)
        self.base.verify(pins, events, stops)
        # The former high phase is now 010. Pin zero and the guard hits are unchanged.
        for t in range(self.base.guards[0].f+2, stops[0]+1):
            pins[0][t] |= 2
        pins.append(bytearray(length))
        pins.extend(p.pins(length) for p in self.table.sources)
        data, held = self.wires[self.reader]

        def high(taps, i):
            return all(not ((pins[t.chip][i-t.delay] >> t.pin) & 1) for t in taps)

        # Check every entry, including those that won't be read.
        for j, value in enumerate(self.table.values):
            for delta in (5, 6, 7):
                require(high(data, g.tail+g.stride*j+delta) == value, "Unstable label")
        at = next(i for i in range(g.tail+3, length) if high(held, i))
        bit = high(data, at)
        due = g.tail+g.stride*sum(g.full(self.word))+5
        if self.mode == "beyond":
            require(at == due+3 and bit != self.table.values[sum(g.full(self.word))],
                    "Expected a silent table error")
        else:
            require(due <= at <= due+2 and bit == self.table.values[sum(g.full(self.word))],
                    "Wrong lookup or aperture")
        stops.append(at+4)
        stops.extend(x.end for x in self.table.sources)
        return Prediction(pins, stops, events, at, bit)

def trial(runner, name, board):
    g, listener = board.grid, board.reader
    ports, hosts = board.program()
    length = max(h.end for h in hosts)
    model = board.predict(length)
    traces, logs, report = bank.execute(runner, name, ports, board.wires, hosts, length, joined=True)
    for i, (tr, log, pins, stop) in enumerate(zip(traces, logs, model.pins, model.stops, strict=True)):
        inspect(log)
        result = bank.receipt(log, TAG, rx=int(i == listener))
        require(tr.stops() == [stop], f"Chip {i} stop {tr.stops()} vs {stop}")
        if (recorded := tr.column(16, before=True)) != pins:
            t = next(j for j in range(length) if recorded[j] != pins[j])
            raise RuntimeError(f"Chip {i} drive at {t} is {recorded[t]}, expected {pins[t]}")
        if i == listener:
            raw = tr.column(19)
            first = next(j for j in range(g.tail+3, length) if raw[j] & 2)
            require(first == model.at and result == str(raw[first] & 1) == binary([model.bit]),
                    "Wrong sample, queued bit or exported bit")
    count, winner, a, b = board.base.read(model.stops)
    offsets = [t.delay for pair in board.wires for net in pair for t in net]
    boot = max(report["boot"])
    report.update(stops=model.stops, wall=length+boot, triggers=model.events,
                  answers=(count, winner, model.bit), labels=board.table.values,
                  expected=board.table.values[count], jitter=(a, b, model.at-g.tail-count*g.stride-5),
                  taps=[offsets.count(i) for i in range(3)], nets=board.nets,
                  reader=listener, commands=sum(1+len(im.words)+len(h.frames)
                                                 for im, h in zip(ports, hosts, strict=True)),
                  frames=[[(t, q.packet) for t, q, _ in h.frames] for h in hosts],
                  service=sum(t-1 for t in report["boot"])+sum(
                      size for h in hosts for _, _, size in h.frames),
                  release=board.release, count_at=boot+model.stops[0], first_at=boot+model.stops[1],
                  read_at=boot+model.at, rx_stop=boot+model.stops[listener],
                  word=board.word, delay=board.mode, tx_bits=0, rx_bits=1,
                  shape=(g.plans, g.roles, g.people))
    return report


def changed(a, b, movers):
    """Allow only the given START times and, if selected, the first RX result."""
    fixed = ("programs", "wall", "commands", "release", "service", "reader", "shape", "nets")
    require(all(a[k] == b[k] for k in fixed), "Input-dependent program or budget")
    starts, replies = [], []
    for i, (x, y) in enumerate(zip(a["frames"], b["frames"], strict=True)):
        require(x[1:] == y[1:] and x[0][1] == y[0][1], "Changed control or packet")
        if x[0][0] != y[0][0]:
            starts.append(i)
        for j, (p, q) in enumerate(zip(a["packets"][i], b["packets"][i], strict=True)):
            if p != q:
                pa = decode_response(int(p, 16))
                pb = decode_response(int(q, 16))
                require(pa.rx_valid == 1 and replace(pa, data=1-pa.data) == pb,
                        "Response changed outside the one data bit")
                replies.append((i, j))
    expected = [] if a["answers"][2] == b["answers"][2] else [(a["reader"], 1)]
    require(starts == movers and replies == expected, f"Moved {starts}, responses {replies}")


def address_controls(runner):
    g = Grid(2, 2, 1)
    table = private(g, (True, False, True))
    # Only the delay on the held pin changes between edge and beyond.
    runs = [trial(runner, "address-"+d, Board(g, 3, table, d))
            for d in ("early", "late", "edge", "beyond")]
    changed(runs[2], runs[3], [])
    require(runs[3]["taps"][2] == 1 and runs[2]["taps"][2] == 0, "Bad overshoot control")
    return runs


def address_private(runner):
    g = Grid(4, 2, 1)
    cases = []
    for tag, word, table in (
            ("deny", 15, "00000"), ("two", 15, "00100"), ("three", 15, "00110"),
            ("move", 63, "00100"), ("grant", 255, "11111")):
        cases.append(trial(runner, "address-"+tag,
                           Board(g, word, private(g, tuple(v == "1" for v in table)), 791)))
    first = cases[0]["reader"]+1
    changed(cases[0], cases[1], [first+2])
    changed(cases[1], cases[2], [first+3])
    changed(cases[1], cases[3], [8, 9])
    return cases


def address_rules(runner):
    g = Grid(7, 2, 1)
    word = 255  # four complete plans
    cases = []
    for tag, lower, upper, rem in (("good", 4, 6, 1), ("short", 5, 6, 1),
                                   ("over", 4, 4, 1), ("off", 4, 6, 0)):
        table = limits(g, lower, upper) & batch(g, 3, rem)
        cases.append(trial(runner, "address-"+tag, Board(g, word, table, 1781)))
    for i in range(3):
        changed(cases[0], cases[i+1], [cases[0]["reader"]+1+i])
    values = tuple(j % 2 == 1 for j in range(g.plans+1))
    for tag, table in (("odd", batch(g, 2, 1)), ("runs", runs(g, values)),
                       ("slots", private(g, values))):
        cases.append(trial(runner, "address-"+tag, Board(g, word, table, "late")))
    require(all(c["answers"] == (4, 0, j == 0) for j, c in enumerate(cases)), "Wrong rule")
    return cases


def address_scale(runner):
    g = Grid(10, 24, 2)
    _, one, two = timed_pins.panel(g.plans, g.roles, g.people)
    cases = [trial(runner, f"address-scale-{i}", Board(g, w, batch(g, 2, 1), "late"))
             for i, w in enumerate((one, two))]
    changed(*cases, [4+(g.roles-1)*g.people])
    require([c["answers"] for c in cases] == [(1, 9, True), (2, 0, False)], "Wrong promotion")
    return cases
