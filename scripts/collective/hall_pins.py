"""Deadline scheduling and two sensitivity sweeps with START and RELEASE.

Every port has a two-word program. The schedule is fixed before launch.
The forward stream books usable slots. Each return carries one number by
permanent release. Final awards and both marks are read from BUSY alone.
"""
from dataclasses import dataclass
from random import Random

from streaming_ready_compile import Cell
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from . import bank, guard_array, hall, veto_pins
from .allocation_pins import HALF, STEP, T, enter, timestamp
from .guard_array import Detector, stream
from .lanes import TAG


@dataclass(frozen=True)
class Train:
    start: int
    count: int
    clock: bool = False

    def port(self):
        if self.clock:
            return stream(Cell(low_cycles=9, high_cycles=2, low_enabled=7))
        return stream(Cell(low_cycles=4, high_cycles=7, low_enabled=7, high_enabled=7))

    @property
    def last(self):
        return self.start+STEP*self.count

    def pins(self, length):
        unit = bytes([7])*10+bytes(2) if self.clock else bytes([7])*STEP
        wave = bytearray(length)
        wave[self.start:self.last+1] = unit*self.count+bytes([7])
        return wave


def mask(t, a, b):
    """Block [a,b). The first and final low ticks are two clocks before strobes."""
    require(0 <= a <= b, "Reversed veto")
    return Train(t+STEP*a-2, b-a) if a < b else Train(T-2*STEP-2, 1)


def credit(p, i):
    return p.n+1+2*(p.depth-1-i)


def reverse(p, i):
    return enter(i)+STEP*credit(p, i)


def periods(p, reserve):
    require(type(reserve) is int and reserve >= sum(p.caps), "Insufficient forward reserve")
    return max(2*p.n+reserve+p.depth, 3*p.n+2*p.depth+2)


def ranks(c, full):
    return range(1 if full else c, c+2)


def guards(p, full):
    def add(t, q, opens=True, match=3):
        return Detector(t-STEP, q, low=4, match=match, opens=opens)

    for i, c in enumerate(p.caps):
        t, r = enter(i), reverse(p, i)
        yield ("carry", i), add(t, p.n+1)
        yield ("claim", i), add(t, c+1, False)
        yield ("pass", i), add(t+HALF, p.n+1)
        for q in ranks(c, full):
            yield ("rank", i, q), add(t, q)
        for k in (0, 1):
            yield ("timer", i, k), add(t, credit(p, i), match=2)
            yield ("block", i, k), add(r, p.n+1, False)
            yield ("reply", i, k), add(r+HALF, 1)
    yield ("loss",), add(enter(p.depth+p.n), 1)


def trains(p, m):
    for i, (a, b, _) in enumerate(p.jobs):
        t, r = enter(i), reverse(p, i)
        yield ("early", i), mask(t, 0, a)
        yield ("late", i), mask(t, b, p.n)
        yield ("force", i), mask(t, p.n+1, p.n+1+credit(p, i))
        yield ("limit", i), mask(r, p.n-a, p.n+1)
    for j, (a, b) in enumerate(p.shut):
        yield ("shut", j), mask(T, a, b)
    # One A net per stage for supply and one clean A net for listeners.
    for i in range((p.depth+3)//3):
        yield ("A", i), Train(T-10, m, True)
    yield ("B",), Train(T+HALF-10, m, True)


class Array:
    def __init__(self, p, kind, *, full=True, reserve=None):
        self.p, self.kind, self.full = p, kind, full
        self.periods = periods(p, sum(p.caps) if reserve is None else reserve)
        require(self.periods <= MAX_BITS, "Strobe count exceeds START")
        self.guards = dict(guards(p, full))
        self.trains = dict(trains(p, self.periods))
        self.ids = {name: i for i, name in enumerate((*self.guards, *self.trains))}
        self.last = self.trains["B",].last
        require(all(0 < tr.count <= MAX_BITS and tr.last <= self.last
                    for tr in self.trains.values()), "Bad train")
        self.wires = list(self.links())
        self.nets = veto_pins.disconnected(self.wires)

    def links(self):
        p, kind = self.p, self.kind
        require(type(kind) is int or kind in ("early", "late", "edge", "beyond"), "Unknown skew")
        rng = Random(kind)

        def tap(name, pin=0):
            if type(kind) is int:
                lag = rng.randrange(2)
            elif kind in ("edge", "beyond"):
                lag = int(name[0] not in ("B", "force", "early", "late"))
                if kind == "beyond" and name == ("block", 0, 0):
                    lag = 2
            else:
                lag = int(kind == "late")
            return bank.Tap(self.ids[name], pin, lag)

        def phase(i):
            return tap(("A", i//3), i % 3)

        for label in self.guards:
            role = label[0]
            if role == "loss":
                yield (tap(("pass", p.depth-1)),), (phase(p.depth),)
                continue
            i = label[1]
            if role in ("carry", "claim", "rank"):
                upstream = ((tap(("pass", i-1)),) if i else
                            tuple(tap(("shut", j)) for j in range(len(p.shut))))
                private = () if role == "carry" else (tap(("early", i)), tap(("late", i)))
                yield (phase(i),)+upstream, private
            elif role == "pass":
                yield (tap(("carry", i)), tap(("claim", i))), (tap(("B",)),)
            else:
                k = label[2]
                if role == "timer":
                    yield (tap(("rank", i, p.caps[i]+k)), tap(("force", i), k)), (phase(p.depth),)
                elif role == "block":
                    yield (tap(("timer", i, k)), tap(("limit", i), k)), (phase(p.depth),)
                else:
                    require(role == "reply", "Unknown guard")
                    later = (tap(("reply", i+1, k)),) if i+1 < p.depth else ()
                    yield (tap(("block", i, k)),)+later, (tap(("B",)),)
        yield from [((), ())]*len(self.trains)

    def program(self):
        devices = (*self.guards.values(), *self.trains.values())
        ports = [g.port() for g in devices]
        hosts = bank.plans(ports)
        for h, g in zip(hosts, devices, strict=True):
            if isinstance(g, Detector):
                bank.launch([h], [g.cells], g.f-90)
            else:
                bank.launch([h], [g.count], g.start-92)
            bank.close(h, TAG, self.last+8)
        return ports, hosts

    def predict(self, length):
        sinks = [tr.pins(length) for tr in self.trains.values()]
        waves, events, stops, live = guard_array.predict(
            self.wires, length, (), tuple(self.guards.values()), sinks, (), STEP, 0, self.last)
        return waves, events, stops+[tr.last for tr in self.trains.values()], live

    def dates(self, stops):
        return {key: timestamp(stops[self.ids[key]], g.f+STEP) for key, g in self.guards.items()}

    def read(self, stops):
        """Only the public completion times and each requester's own inputs."""
        p = self.p
        dates = self.dates(stops)
        result = tuple((dates["reply", i, 0], dates["reply", i, 1]) for i in range(p.depth))
        marks = hall.members(p.n, p.jobs, result)
        awards = []
        if self.full:
            for i, c in enumerate(p.caps):
                paid = tuple(dates["rank", i, q] for q in range(1, c+1))
                require(all(a < b for a, b in zip(paid, paid[1:])), "Non-increasing award dates")
                awards.append(tuple(j for j in paid if j < p.n))
        return (dates["loss",], *marks), result, tuple(awards)

    def check_events(self, events):
        """Reconstruct every event index from the logical schedule."""
        p = self.p
        predicted = {}
        owed = 0
        replies = hall.returns(p.n, p.supply, p.jobs)
        for i, (carry, claim, sent) in enumerate(p.market().pipeline()):
            predicted["carry", i] = carry
            predicted["claim", i] = claim
            predicted["pass", i] = sent
            c, k = p.caps[i], credit(p, i)
            owed += c-sum(j < p.n for j in claim[:c])
            for q in ranks(c, self.full):
                predicted["rank", i, q] = claim[:q]
            for side, delay in enumerate(replies[i]):
                h, w = max(0, p.n-claim[c-1+side]), p.n-p.jobs[i][0]
                require(h <= w, "Bad reversed threshold")
                # While the rank guard is live, then during the forced interval.
                count = p.n+1-h
                predicted["timer", i, side] = (*range(count), *range(p.n+1, k+h))
                # Read only through reverse slot n. Drain N+1 total veto credits.
                predicted["block", i, side] = (*range(h, w), *range(p.n+1, 2*p.n+2-(w-h)))
                fault = self.kind == "beyond" and (i, side) == (0, 0)
                predicted["reply", i, side] = (0 if fault else delay,)
        predicted["loss",] = (owed,)
        jitter = [0, 0]
        for key, g in self.guards.items():
            observed = events[self.ids[key]]
            for t, j in zip(observed, predicted[key], strict=True):
                lag = t-(g.f+STEP+STEP*j)
                require(lag in (0, 1), f"Guard {key} slot {j} escaped aperture by {lag}")
                jitter[lag] += 1
        return jitter


def trial(runner, name, p, kind, *, full=True, reserve=None):
    board = Array(p, kind, full=full, reserve=reserve)
    ports, hosts = board.program()
    length = max(h.end for h in hosts)
    waves, events, stops, live = board.predict(length)
    jitter = board.check_events(events)
    report = guard_array.check(runner, name, ports, board.wires, hosts, (), STEP, 0,
                               waves, stops, live)
    score, dates, rows = board.read(report["stops"])
    loss, low, high = score
    x = p.supply
    schedules, _, supply = p.market().scan()
    require(not full or rows == schedules, "Different awards")
    require(loss == sum(p.caps)-sum(map(len, schedules)), "Wrong missed count")
    want = hall.returns(p.n, x, p.jobs)
    optimal = hall.cuts(x, p.rows, p.caps) if p.depth <= 12 else hall.sets(x, p.rows, p.caps)
    effects = None
    if kind == "beyond":
        require(score == (1, 0, 1) and dates == ((0, 4),) and optimal == (1, 1, 1),
                "Different delay fault")
    elif not p.ordered:
        require(not hall.gamma(p.rows) and loss > optimal[0], "Missing order violation")
    else:
        require(score == optimal and dates == want, "Return edge mismatch")
        if full:
            awards = tuple(sum(1 << j for j in row) for row in rows)
            for pick in (low, high):
                hall.certify(x, p.rows, p.caps, awards, loss, pick)
        effects = hall.verify_changes(p.n, x, p.rows, p.caps, score)
    boot = max(report["boot"])
    cold = {key: boot+stops[i] for key, i in board.ids.items()}
    lags = [tap.delay for pair in board.wires for line in pair for tap in line]
    service = sum(size for h in hosts for _, _, size in h.frames)+sum(t-1 for t in report["boot"])
    report.update(n=p.n, jobs=p.jobs, shut=p.shut, full=full, periods=board.periods, delay=kind,
                  taps=[lags.count(i) for i in range(3)], nets=board.nets, service=service,
                  guards=len(board.guards), strobes=(p.depth+3)//3+1, contacts=jitter, supply=supply,
                  effects=effects, dates=dates, score=score, optimal=optimal, awards=rows,
                  deficit_at=cold["loss",], returns_at=max(t for k, t in cold.items() if k[0] == "reply"),
                  ranks_at=max(t for k, t in cold.items() if k[0] == "rank" and k[2] <= p.caps[k[1]]),
                  launches=[(t, q.packet) for h in hosts for t, q, _ in h.frames[:1]],
                  release=board.last+8, tx_bits=0, rx_bits=0)
    return report


def stress():
    return hall.Day(4, ((0, 1, 2),))


def cases():
    yield hall.Day(2, ((0, 2, 1), (0, 1, 1)))  # stable, one below maximum
    yield hall.Day(1, ((0, 1, 1),))
    yield hall.Day(3, ((0, 3, 3),)*3, ((0, 3),))  # no supply
    yield hall.Day(5, ((0, 0, 3), (0, 4, 4), (5, 5, 1)))
    yield hall.Day(12, ((0, 2, 1), (0, 2, 3), (3, 5, 2), (6, 7, 3), (8, 12, 1)))
    yield hall.Day(13, ((0, 9, 7), (3, 10, 8), (9, 13, 2)), ((1, 3), (2, 4), (12, 13)))


def chain(d, move, extra=False):
    require(d > 1 and move in (0, 1), "Expected a chain and a binary alternative")
    if extra:
        # The selected suffix must reach back to the preceding award.
        jobs = tuple((max(0, i-1), i+1, 1) for i in range(d))
        return hall.Day(d+2, jobs+((d+1-2*move, d+2, 1),), ((d, d+2),))
    jobs = tuple((i, i+2, 1) for i in range(d))
    return hall.Day(d+2, jobs, ((d+1-move, d+2-move),))


def panel():
    return hall.Day(512, ((0, 3, 1), (0, 60, 4), (60, 136, 3), (138, 248, 2),
                          (485, 504, 4), (501, 512, 2)),
                    ((1, 58), (62, 122), (120, 135), (211, 248), (369, 453),
                     (470, 501), (504, 510)))


def hall_controls(runner):
    runs = [trial(runner, "hall-"+k, stress(), k) for k in ("early", "late", "edge", "beyond")]
    good, bad = runs[-2:]
    require(good["packets"] == bad["packets"] and good["awards"] == bad["awards"]
            and bad["taps"][2] == 1 and good["score"] == (1, 1, 1)
            and bad["score"] == (1, 0, 1), "Expected isolated return failure")
    return runs


def hall_small(runner):
    return [trial(runner, f"hall-case-{i}", p, 3347+i, full=i != 5)
            for i, p in enumerate(cases())]


def hall_chain(runner):
    runs = []
    for tag, extra, d in (("add", False, 12), ("remove", True, 10)):
        a, b = [trial(runner, f"hall-{tag}-{v}", chain(d, v, extra), 9263) for v in (0, 1)]
        same = ("awards", "programs", "supply", "wall", "release", "deficit_at", "ranks_at")
        require(all(a[k] == b[k] for k in same), "Expected the same schedule and costs")
        changed = [(x, y) for x, y in zip(a["launches"], b["launches"], strict=True) if x != y]
        if extra:
            require(a["score"] == (1, 1024, 2047) and b["score"] == (1, 2047, 2047)
                    and len(changed) == 2, "Expected a chain of forced members")
        else:
            require(a["score"] == (0, 0, 0) and b["score"] == (0, 0, 4095)
                    and len(changed) == 1 and a["packets"] == b["packets"], "Spare capacity")
            ((t, x), (u, y)), = changed
            require(x == y and t == u+STEP, "Only the time of one START should change")
        runs.extend((a, b))
    return runs


def hall_panel(runner):
    result = trial(runner, "hall-panel", panel(), 5134)
    require(result["score"] == (3, 19, 55), "Expected three classes")
    return [result]
