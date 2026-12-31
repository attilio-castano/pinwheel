"""One timed veto per occurrence, a shared set of at most four strobes,
and one unmodified waiting guard per group. The only result needed is
when the last guard finishes. The test also checks every internal date.
"""
from dataclasses import dataclass
from random import Random

from streaming_ready_compile import Cell
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from . import bank, guard_array, veto_pins
from .guard_array import Detector, stream
from .lanes import TAG
from .timed_formulas import both, either, menu, winner

PERIOD = 4
STEP = 5


@dataclass(frozen=True)
class Train:
    start: int
    count: int
    beat: bool = False

    @property
    def end(self):
        return self.start + PERIOD*self.count

    def port(self):
        return stream(Cell(low_cycles=1, high_cycles=2, low_enabled=7,
                           high_enabled=0 if self.beat else 7))

    def pins(self, length):
        unit = bytes((7, 7, 0, 0)) if self.beat else bytes([7])*PERIOD
        w = bytearray(length)
        w[self.start:self.end+1] = unit*self.count+bytes([7])
        return w


def decode(t, stop):
    delta = stop-(t+4)
    j, d = divmod(delta, PERIOD)
    require(j >= 0 and d <= 1, "Falling edge outside the arrival aperture")
    return j, d


class Chain:
    def __init__(self, plan, word, delay):
        require(type(word) is int and word >= 0, "Invalid input word")
        self.plan, self.word = plan, word
        self.b, self.k = len(plan.groups), plan.limit
        self.guards = tuple(Detector(self.t(i)-6, 1, low=4, match=3, opens=True)
                            for i in range(self.b))
        self.trains = tuple(self.sources())
        self.last = self.t(self.b-1)+PERIOD*self.k+5
        self.release = self.last+150
        require(all(0 < tr.count <= MAX_BITS and 92 <= tr.start < tr.end <= self.last
                    for tr in self.trains), "Source schedule does not fit")
        self.wires = list(self.links(delay))
        self.nets = veto_pins.disconnected(self.wires)

    def t(self, i):
        return 128+PERIOD*self.k+STEP*i

    def sources(self):
        for i, group in enumerate(self.plan.groups):
            for v in group:
                # The only input-dependent decision in all the host scripts.
                early = 0 if self.word & (1 << v.owner) else PERIOD*self.k
                yield Train(self.t(i)+PERIOD*v.lo-2-early, v.hi-v.lo)
        for phase in range(min(PERIOD, self.b)):
            extra = STEP*((self.b-1-phase)//PERIOD)
            yield Train(self.t(phase)-2, self.k+1+extra, True)

    def links(self, delay):
        require(type(delay) is int or delay in ("early", "late", "edge", "beyond"),
                "Unknown delay model")
        rng = Random(delay)
        offset = self.b
        beats = self.b+len(self.plan.sends)

        def tap(chip, i, source):
            if type(delay) is int:
                d = rng.randrange(2)
            elif delay in ("edge", "beyond"):
                d = int(source == "handoff" or (source == "beat" and i == 0))
                if delay == "beyond" and source == "handoff" and i == 1:
                    d = 2
            else:
                d = int(delay == "late")
            return bank.Tap(chip, 0, d)

        for i, group in enumerate(self.plan.groups):
            upstream = (tap(i-1, i, "handoff"),) if i else ()
            gates = tuple(tap(offset+j, i, "veto") for j in range(len(group)))
            yield upstream+gates, (tap(beats+i % PERIOD, i, "beat"),)
            offset += len(group)
        yield from [((), ())]*len(self.trains)

    def program(self):
        parts = self.guards+self.trains
        ports = [device.port() for device in parts]
        hosts = bank.plans(ports)
        for h, device in zip(hosts, parts, strict=True):
            if isinstance(device, Detector):
                bank.launch([h], [1], device.f-90)
            else:
                bank.launch([h], [device.count], device.start-92)
            require(h.end <= self.release, "Release deadline too early")
            bank.close(h, TAG, self.release)
        return ports, hosts

    def predict(self, length):
        require(length > self.last, "Truncated schedule")
        signals = [tr.pins(length) for tr in self.trains]
        waves, events, stops, replies = guard_array.predict(
            self.wires, length, (), self.guards, signals, (), PERIOD, 0, self.last)
        return waves, events, stops+[tr.end for tr in self.trains], replies

    def read(self, stops):
        dates, jitter = zip(*(decode(self.t(i), stops[i]) for i in range(self.b)))
        return dates, jitter, max(0, dates[-1]-self.plan.width)


def trial(runner, name, plan, word, delay, *, fault=None):
    board = Chain(plan, word, delay)
    ports, hosts = board.program()
    length = max(h.end for h in hosts)
    waves, events, stops, live = board.predict(length)
    report = guard_array.check(runner, name, ports, board.wires, hosts, (), PERIOD, 0,
                               waves, stops, live)
    dates, jitter, answer = board.read(report["stops"])
    target = plan.trace(word)
    require(dates == (target if fault is None else fault), "Unexpected intermediate date")
    require((fault is None) == (dates == target), "Undetected control")
    require(all(hit == [stops[i]-4] for i, hit in enumerate(events)), "Ambiguous trigger")
    lags = [v.delay for pair in board.wires for line in pair for v in line]
    boot = max(report["boot"])
    service = sum(t-1 for t in report["boot"])+sum(size for h in hosts for _, _, size in h.frames)
    report.update(word=word, delay=delay, dates=dates, target=target, jitter=jitter, answer=answer,
                  senders=len(plan.sends), guards=board.b, strobes=min(PERIOD, board.b),
                  taps=[lags.count(i) for i in range(3)], nets=board.nets, service=service,
                  first=boot+board.t(0), result=boot+stops[board.b-1], release=board.release,
                  frames=[[(t, q.packet) for t, q, _ in h.frames] for h in hosts],
                  limit=plan.limit, failure=plan.width, tx_bits=0, rx_bits=0)
    return report


def moves(a, b):
    fixed = ("programs", "packets", "first", "release", "wall", "commands", "limit", "service")
    require(all(a[k] == b[k] for k in fixed), "Input leaked into commands, replies or budget")
    changes = []
    for i, (x, y) in enumerate(zip(a["frames"], b["frames"], strict=True)):
        require(x[1:] == y[1:] and x[0][1] == y[0][1], "Different packet contents or RELEASE")
        if x[0] != y[0]:
            change = y[0][0]-x[0][0]
            require(abs(change) == PERIOD*a["limit"], "Unexpected START shift")
            changes.append((i, change))
    return changes


def panel(plans, roles, volunteers):
    """All volunteers have a fixed role in one plan and independent inputs."""
    require(plans > 1 and roles > 1 and volunteers > 1, "Small panel")
    rules, no_last = [], 0
    for i in range(plans):
        needs = []
        for j in range(roles):
            first = (i*roles+j)*volunteers
            needs.append(either(*range(first, first+volunteers)))
            if j < roles-1 or i == plans-1:
                no_last |= 1 << (first+(3*i+j) % volunteers)
        rules.append(both(*needs))
    return tuple(rules), no_last, no_last | (1 << ((roles-1)*volunteers))


def timed_controls(runner):
    plan = menu(either(both(0, 1), both(2, 3)))
    runs = [trial(runner, "timed-"+d, plan, 9, d) for d in ("early", "late", "edge")]
    bad = trial(runner, "timed-beyond", plan, 9, "beyond", fault=(1, 3))
    good = runs[-1]
    require(not moves(good, bad) and bad["taps"][2] == 1 and
            good["dates"] == (1, 1) and good["answer"] == 0 and bad["answer"] == 1,
            "Expected one out-of-contract false positive")
    return runs+[bad]


def timed_small(runner):
    runs = []
    for name, rules, n in (("choice", (both(0, 1), 2), 3),
                           ("joint", (either(both(0, 1), both(2, 3)),), 4)):
        plan = menu(*rules)
        for word in range(1 << n):
            a = trial(runner, f"timed-{name}-{word}", plan, word, 5103)
            require(a["answer"] == winner(rules, word), "Unexpected choice")
            if word == 0:
                origin = a
            require(len(moves(origin, a)) == word.bit_count(), "Unexpected number of shifts")
            runs.append(a)
    return runs


def timed_plans(runner):
    rules, late, early = panel(8, 4, 4)
    plan = menu(*rules)
    runs = []
    for i, word in enumerate((late, early, 0, (1 << 128)-1)):
        result = trial(runner, f"timed-plan-{i}", plan, word, 23914)
        require(result["answer"] == winner(rules, word), "Incorrect feasible plan")
        runs.append(result)
    a, b = runs[:2]
    require(a["answer"] == 1 and b["answer"] == 8 and moves(a, b) == [(20, 128)],
            "Expected one volunteer to change priority")
    require(len(moves(*runs[2:])) == 128, "Not every volunteer toggled")
    return runs


def timed_scale(runner):
    rules, late, early = panel(10, 24, 2)
    plan = menu(*rules)
    runs = []
    for i, word in enumerate((late, early)):
        result = trial(runner, f"timed-scale-{i}", plan, word, "late")
        require(result["answer"] == winner(rules, word), "Incorrect decision at scale")
        runs.append(result)
    require(moves(*runs) == [(56, 960)], "Unexpected second change")
    return runs
