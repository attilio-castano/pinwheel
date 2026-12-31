"""One active pulse per volunteer. No assignment-dependent packet bytes.

The long recovery interval of guard F merges all empty roles in one
plan into one match. Its BUSY fall encodes the number of complete plans.
A second listener sees the first one on a checkpoint within each plan.
"""
from dataclasses import dataclass
from random import Random

from streaming_ready_compile import Cell
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from . import bank, guard_array, timed_pins, veto_pins
from .guard_array import Detector, stream
from .lanes import TAG


@dataclass(frozen=True)
class Grid:
    plans: int
    roles: int
    people: int

    def __post_init__(self):
        require(all(type(n) is int and n > 0 for n in (self.plans, self.roles, self.people)),
                "Invalid team size")
        require(self.plans < MAX_BITS and self.gap-3 <= 256, "Program limits")

    @property
    def size(self):
        return self.plans*self.roles*self.people

    @property
    def width(self):
        return 3*self.roles

    @property
    def gap(self):
        return 2*self.width+2

    @property
    def stride(self):
        return self.width+4

    def t(self, i):
        return self.width+128+self.gap*i

    @property
    def tail(self):
        return self.t(self.plans)

    def probe(self, i):
        return self.t(i)+self.width+3

    def slot(self, voter):
        i, j = divmod(voter//self.people, self.roles)
        return self.t(i)+3*j

    def full(self, word):
        """Independent Boolean definition, with first plan at index zero."""
        require(type(word) is int and 0 <= word < (1 << self.size), "Invalid voter word")
        return tuple(all(any(word & (1 << ((i*self.roles+j)*self.people+k))
                             for k in range(self.people)) for j in range(self.roles))
                     for i in range(self.plans))


@dataclass(frozen=True)
class Pulse:
    start: int
    count: int = 1
    low: int = 1
    high: int = 1
    vote: bool = True

    @property
    def end(self):
        return self.start+self.count*(self.low+1+self.high)

    def port(self):
        return stream(Cell(low_cycles=self.low, high_cycles=self.high, low_enabled=7,
                           high_enabled=7 if self.vote else 0))

    def pins(self, length):
        span = bytes([7])*(self.low+1)+bytes([7 if self.vote else 0])*self.high
        wave = bytearray(length)
        wave[self.start:self.end+1] = span*self.count+bytes([7])
        return wave


class Board:
    """Indices 0 and 1 are F and its listener. Two periodic masks follow."""
    def __init__(self, grid, word, delay):
        self.grid, self.word = grid, word
        g = grid
        self.delay = delay
        p, u = g.plans, g.width
        self.guards = (Detector(g.t(0)-u-3, p+1, low=u+1, match=3),
                       Detector(g.probe(0)-6, 1, low=4, match=3, opens=True))
        self.masks = (Pulse(g.t(0)-u-3, p+1, low=u+2, high=u-1, vote=False),
                      Pulse(g.probe(0)-(g.gap-2), p+1, low=g.gap-3, high=2, vote=False))
        self.votes = tuple(Pulse(g.slot(v)-1 if word & (1 << v) else g.t(0)-10)
                           for v in range(g.size))
        self.last = max(g.tail+p*g.stride+5, g.probe(p)+5)
        self.release = self.last+160
        self.wires = self.links()
        self.nets = veto_pins.disconnected(self.wires)

    def links(self):
        mode = self.delay
        require(type(mode) is int or mode in ("early", "late", "near", "beyond", "fill", "hide"),
                "Unknown skew")
        rng = Random(mode)

        def tap(chip):
            if type(mode) is int:
                lag = rng.randrange(2)
            elif mode in ("early", "late"):
                lag = int(mode == "late")
            elif chip == 4:
                lag = 2 if mode in ("beyond", "hide") else 1
            else:
                lag = int(chip == 2 and mode in ("fill", "hide"))
            return bank.Tap(chip, 0, lag)

        data = tuple(tap(i+4) for i in range(self.grid.size))
        return [(data, (tap(2),)), ((tap(0),), (tap(3),))]+[((), ())]*(self.grid.size+2)

    def program(self):
        parts = self.guards+self.masks+self.votes
        ports = [part.port() for part in parts]
        hosts = bank.plans(ports)
        for part, h in zip(parts, hosts, strict=True):
            if isinstance(part, Detector):
                bank.launch([h], [part.cells], part.f-90)
            else:
                require(part.start >= 92 and part.end <= self.last, "Invalid source phase")
                bank.launch([h], [part.count], part.start-92)
            require(h.end <= self.release, "Service overflow")
            bank.close(h, TAG, self.release)
        return ports, hosts

    def predict(self, length):
        masks = self.masks+self.votes
        waves = [m.pins(length) for m in masks]
        pins, events, stops, live = guard_array.predict(
            self.wires, length, (), self.guards, waves, (), self.grid.gap, 0, self.last)
        return pins, events, stops+[m.end for m in masks], live

    def read(self, stops):
        """Decode only final timestamps, independently of the pulse model."""
        g = self.grid
        count, a = divmod(stops[0]-g.tail-4, g.stride)
        first, b = divmod(stops[1]-g.probe(0)-4, g.gap)
        require(0 <= first <= g.plans and 0 <= count <= g.plans and
                a < 2 and b < 2, "Unusable timestamp")
        return count, first, a, b

    def verify(self, pins, events, stops, fault=None):
        """Compare both guard hits and all three possible checkpoint samples."""
        g = self.grid
        expected = g.full(self.word)
        rows = expected if fault is None else fault
        require((fault is None) == (rows == expected), "Expected a changed answer")
        count, first, a, b = self.read(stops)
        require(count == sum(rows) and first == next((i for i, x in enumerate(rows) if x), g.plans),
                "Count or first plan")
        require(events[1] == [g.probe(first)+b], "First-plan poll")
        failures = tuple(i for i, x in enumerate(rows) if not x)
        for i, hit in zip(failures, events[0][:len(failures)], strict=True):
            require(g.t(i) <= hit <= g.t(i)+g.width-2, "Failure not in its plan")
        require(events[0][len(failures):] == [g.tail+a+k*g.stride for k in range(count+1)],
                "Unexpected drain timing")
        for i, good in enumerate(rows):
            for delta in range(-1, 3):
                require((pins[0][g.probe(i)+delta] == 0) == good, "Wrong checkpoint level")
        return expected, rows


def trial(runner, name, grid, word, delay, fault=None):
    board = Board(grid, word, delay)
    ports, hosts = board.program()
    pins, events, stops, live = board.predict(max(h.end for h in hosts))
    expected, rows = board.verify(pins, events, stops, fault)
    report = guard_array.check(runner, name, ports, board.wires, hosts, (), grid.gap, 0,
                               pins, stops, live)
    count, first, a, b = board.read(report["stops"])
    offsets = [tap.delay for pair in board.wires for line in pair for tap in line]
    boot = max(report["boot"])
    service = sum(t-1 for t in report["boot"])+sum(size for h in hosts for _, _, size in h.frames)
    report.update(word=word, delay=delay, answers=(count, first), expected=expected, plans=rows,
                  triggers=events, jitter=(a, b), taps=[offsets.count(i) for i in range(3)],
                  nets=board.nets, frames=[[(t, q.packet) for t, q, _ in h.frames] for h in hosts],
                  service=service, first=boot+grid.t(0), release=board.release, count_at=boot+stops[0],
                  first_at=boot+stops[1], tx_bits=0, rx_bits=0,
                  shape=(grid.plans, grid.roles, grid.people))
    return report


def moved(a, b):
    fixed = ("programs", "packets", "first", "wall", "commands", "release", "service")
    require(all(a[k] == b[k] for k in fixed), "Input-dependent commands or budget")
    changes = []
    for i, (x, y) in enumerate(zip(a["frames"], b["frames"], strict=True)):
        require(x[1:] == y[1:] and x[0][1] == y[0][1], "Packet bytes differ")
        if x[0][0] != y[0][0]:
            changes.append((i, x[0][0], y[0][0]))
    return changes


def team_controls(runner):
    grid = Grid(2, 3, 1)
    runs = [trial(runner, "team-"+d, grid, 63, d) for d in ("early", "late", "near")]
    late = trial(runner, "team-beyond", grid, 63, "beyond", (False, True))
    shown = trial(runner, "team-fill", grid, 61, "fill")
    hidden = trial(runner, "team-hide", grid, 61, "hide", (True, True))
    for a, b in ((runs[-1], late), (shown, hidden)):
        require(not moved(a, b) and b["taps"][2] == 1 and
                {a["answers"], b["answers"]} == {(1, 1), (2, 0)}, "Expected skew control")
    return [*runs, late, shown, hidden]


def team_small(runner):
    g = Grid(3, 2, 1)
    return [trial(runner, f"team-small-{x}", g, x, 2281+x)
            for x in (0, 1, 2, 3, 7, 12, 16, 28, 32, 48, 51, 60, 61, 63)]


def pair(runner, grid, kind, label):
    key = grid.plans, grid.roles, grid.people
    _, late, early = timed_pins.panel(*key)
    a = trial(runner, f"team-{label}-0", grid, late, kind)
    b = trial(runner, f"team-{label}-1", grid, early, kind)
    v = (grid.roles-1)*grid.people
    require(a["answers"] == (1, grid.plans-1) and b["answers"] == (2, 0) and
            moved(a, b) == [(4+v, grid.t(0)-102, grid.slot(v)-93)], "Unexpected promotion")
    return [a, b]


def team_plans(runner):
    g = Grid(8, 4, 4)
    return [*pair(runner, g, 23914, "plans"),
            trial(runner, "team-none", g, 0, 23914),
            trial(runner, "team-all", g, (1 << g.size)-1, 23914)]


def team_scale(runner):
    return pair(runner, Grid(10, 24, 2), "late", "scale")
