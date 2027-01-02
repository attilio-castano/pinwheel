"""First common assignment with a full digital tick of path uncertainty.

Every input of the bank can read each driver with its own zero or one
tick delay. This runner chooses a fixed lag per tap. The data strobe,
blank and clear use the same enable pins and no external waveforms.
"""
from dataclasses import dataclass
from random import Random

from streaming_ready_compile import Cell
from streaming_wire_cases import require

from . import bank, guard_array, option_pins, options, veto_pins
from .booking_pins import script
from .feedback_pins import START
from .guard_array import Detector, stream
from .lanes import TAG
from .programs import binary

T = 352
STEP = 12
CLEAR = 10


@dataclass(frozen=True)
class Driver:
    delta: int
    low: int
    reverse: bool

    @property
    def start(self):
        return T-2+self.delta

    @property
    def sample(self):
        return self.start+self.low-2

    @property
    def mask(self):
        return (0, 6) if self.reverse else (6, 0)


OPEN_A = Driver(-3, 4, False)
CLOSE_A = Driver(-1, 4, True)
OPEN_B = Driver(-1, 8, False)
CLOSE_B = Driver(0, 9, True)


def readers(p):
    """Keep all owners of a lane in phase, including the early duplex samples."""
    half = (p.k+1)//2
    columns = (half+p.owners-1)//p.owners
    roles = [OPEN_A, CLOSE_A]+[OPEN_B]*columns+[CLOSE_B]*columns
    roles.extend([CLOSE_B]*max(0, p.k-len(roles)))
    assigned = roles[:p.k]*p.owners
    for item, count in ((OPEN_A, 1), (CLOSE_A, 1), (OPEN_B, half), (CLOSE_B, half)):
        assigned.extend([item]*max(0, count-assigned.count(item)))
    return (None,)*p.lanes+tuple(assigned)


def phases(rx):
    return tuple(d.sample if d else None for d in rx)


def times(p):
    end = T+STEP*p.n
    return end, end+5, end+5+CLEAR*(p.n+1)


def detectors(p, quotas=None):
    cold = Detector(T-12, p.n+1, low=4, match=3)
    hot = Detector(T-3, p.n+1, low=4, match=3)
    if quotas is None:
        monitors = (cold,)*p.copies
    else:
        require(quotas and all(type(q) is int and 1 <= q <= p.n+1 for q in quotas),
                "Invalid listener credits")
        monitors = tuple(Detector(T-12, q, low=4, match=3) for q in quotas)
    return (cold,)*(2*p.k)+(hot,)+(cold,)*(p.k-1)+monitors


def clamps(p):
    return (p.k+4)//3


def layout(p, rx, delay, *, quotas=None):
    """Map (role, receiver, source, pin) to an integral lag per directed tap."""
    tx = len(rx)
    back = tx+2*p.k
    echo = back+p.k
    clamp = echo+(p.copies if quotas is None else len(quotas))
    clocks = {a: [i for i, x in enumerate(rx) if a == x] for a in (OPEN_A, CLOSE_A, OPEN_B, CLOSE_B)}

    def tap(role, dest, src, pin):
        return bank.Tap(src, pin, delay(role, dest, src, pin))

    def data(dest, a, b):
        return tuple(tap("data", dest, a*p.lanes+u*p.k+b, 0) for u in range(p.owners))

    def mask(dest, b):
        # Group b or, after all k groups, the common strobe and the feedback line.
        if b < p.k:
            role, i, left, right = "B", b, OPEN_B, CLOSE_B
        else:
            role, i, left, right = "A", b-p.k, OPEN_A, CLOSE_A
        return (tap("clamp", dest, clamp+b//3, b % 3),
                tap(role, dest, clocks[left][i//2], 1+i % 2),
                tap(role, dest, clocks[right][i//2], 1+i % 2))

    def group(b):
        dest = back+b
        main = mask(dest, b)+(tap("grant0", dest, tx+b, 0), tap("grant1", dest, tx+p.k+b, 0))
        return main+(tap("echo", dest, echo+b//3, b % 3),) if quotas is None else main

    def z(dest):
        return mask(dest, p.k+1)+tuple(tap("back", dest, back+b, 0) for b in range(p.k))

    wires = [(data(i, 1, (i-p.lanes) % p.k) if p.lanes <= i < 2*p.lanes else (), ())
             for i in range(tx)]
    wires.extend((mask(tx+q, p.k), data(tx+q, q//p.k, q % p.k)) for q in range(2*p.k))
    wires.extend((group(b), data(back+b, 0, b)) for b in range(p.k))
    wires.extend((z(i), mask(i, p.k)) for i in range(echo, clamp))
    wires.extend([((), ())]*clamps(p))
    return wires, veto_pins.disconnected(wires)


def cell(d):
    if d is None:
        return Cell(low_cycles=1, high_cycles=4, transmit=True, tx_enable_mode=True)
    left, right = d.mask
    return Cell(low_cycles=d.low, high_cycles=STEP-1-d.low, low_enabled=left,
                high_enabled=right, transmit=True, receive=True, tx_enable_mode=True)


def program(p, rx, *, quotas=None):
    guards = detectors(p, quotas)
    ports = [stream(cell(d)) for d in rx]+[g.port() for g in guards]
    ports.extend([stream(Cell(low_cycles=7, high_cycles=2, low_enabled=7))]*clamps(p))
    hosts = bank.plans(ports)
    tx = len(rx)
    packets = option_pins.words(p, rx)
    bank.launch(hosts[:tx], list(map(len, packets)), 0)
    for h, d, payload in zip(hosts[:tx], rx, packets, strict=True):
        script(h, payload, STEP if d else STEP//2, d is not None, overlap=True)
        first = d.start+1 if d else T-1
        h.frames = [(t+first-START, req, n) for t, req, n in h.frames]
    _, start, last = times(p)
    for h, g in zip(hosts[tx:tx+len(guards)], guards, strict=True):
        bank.launch([h], [g.cells], g.f-90)
        bank.close(h, TAG, last+8)
    for h in hosts[tx+len(guards):]:
        bank.launch([h], [p.n+1], start-92)
        bank.close(h, TAG, last+8)
    return ports, hosts


def predicted(p, rx, wires, length, *, quotas=None):
    sources, done = [], []
    for d, data in zip(rx, option_pins.words(p, rx), strict=True):
        w = bytearray(length)
        step = STEP if d else STEP//2
        start = d.start+1 if d else T-1
        left, right = d.mask if d else (0, 0)
        low = d.low if d else 1
        at = start-START+92
        w[at:start] = bytes([left])*(start-at)
        for j, x in enumerate(data):
            bit = int(x == "0")
            t = start+step*j
            w[t:t+step] = bytes([left+bit]*low+[right+bit]*(step-1-low)+[left])
        sources.append(w)
        done.append(start-1+step*len(data))
    _, start, last = times(p)
    clamp = bytearray(length)
    clamp[start:last+1] = bytes([7]*8+[0, 0])*(p.n+1)+bytes([7])
    waves, events, stops, replies = guard_array.predict(
        wires, length, sources, detectors(p, quotas), [clamp]*clamps(p), phases(rx), STEP, p.n+1, last)
    return waves, events, done+stops+[last]*clamps(p), replies


def windows(p, history):
    """Earliest expected hit of each contact. Each can be one tick later."""
    end = times(p)[0]

    def clear(data):
        require(len(data) <= p.n, "No clearing credit")
        return data+[end+13+CLEAR*j for j in range(p.n+1-len(data))]

    for b in range(2*p.k):
        yield clear([T+STEP*j for j, (_, yes, _, _) in enumerate(history) if yes[b]])
    for b in range(p.k):
        yield clear([T+6+STEP*j for j, (*_, block) in enumerate(history) if block[b]])
    for _ in range(p.copies):
        yield clear([T+STEP*j for j, (z, *_) in enumerate(history) if z])


def expected(p, rx, history):
    """Every populated slow port reads exactly one second-option approval."""
    for i, d in enumerate(rx):
        if not d:
            yield None
        elif i >= 2*p.lanes:
            yield "0"*(p.n+1)
        else:
            yield binary(not yes[p.k+i % p.k] for _, yes, _, _ in history)


def decode(n, k, owners, echo_fall, replies):
    """Observe one BUSY fall. Choose one implementation from each local RX stream."""
    j, slack = divmod(echo_fall-(T+STEP*n+17), CLEAR)
    require(0 <= j <= n and slack <= 1, "Echo timestamp outside both ticks")
    for u in range(owners):
        offset = k*(owners+u)
        word = None if j == n else binary(replies[offset+b][j] == "0" for b in range(k))
        yield j, word


def lag(kind):
    if kind in ("early", "late"):
        return lambda *_: int(kind == "late")
    if kind in ("edge", "beyond"):
        def stress(role, *_):
            if role == "grant0" and kind == "beyond":
                return 2
            return int(role in ("A", "grant0", "grant1", "back", "data", "echo"))
        return stress
    require(type(kind) is int, "Unknown delay case")
    rng = Random(kind)
    return lambda *_: rng.randrange(2)


def validate(p, rx, events, stops, replies):
    history = p.history()
    require(tuple(expected(p, rx, history)) == replies, "Incorrect votes")
    jitter = []
    for want, got in zip(windows(p, history), events, strict=True):
        jitter.extend(i-j for i, j in zip(got, want, strict=True))
    require(all(d in (0, 1) for d in jitter), "Early, extra or late contact")
    first = next(iter(p.answers()), p.n)
    echo = len(rx)+3*p.k
    require(all(stops[i]-(times(p)[0]+17+CLEAR*first) in (0, 1)
                for i in range(echo, echo+p.copies)), "Echo time")
    return jitter.count(0), jitter.count(1)


def trial(runner, name, p, kind):
    rx = readers(p)
    wires, nets = layout(p, rx, lag(kind))
    ports, hosts = program(p, rx)
    waves, events, stops, replies = predicted(p, rx, wires, max(h.end for h in hosts))
    if kind == "beyond":
        require([row[0] for row in events] == [353, 377, 358, 377], "Different error")
        jitter = None
    else:
        jitter = validate(p, rx, events, stops, replies)
    packets = option_pins.words(p, rx)
    out = guard_array.check(runner, name, ports, wires, hosts, phases(rx), STEP, p.n+1,
                            waves, stops, replies, send_counts=tuple(map(len, packets)))
    fall = out["stops"][len(rx)+3*p.k]
    answer = tuple(decode(p.n, p.k, p.owners, fall, out["live"]))
    require(len(set(answer)) == 1, "Owners disagree")
    j, word = answer[0]
    want = next(iter(p.answers()), p.n)
    if kind == "beyond":
        require(j == p.n and want == 0, "Control did not lose the solution")
    else:
        require(j == want and (j == p.n or p.check(j, word)), "Incorrect joint assignment")
    paths = [d.delay for pair in wires for line in pair for d in line]
    out.update(k=p.k, n=p.n, owners=p.owners, nets=nets, tx=len(rx), tx_bits=sum(map(len, packets)),
               delay=kind, paths=[paths.count(j) for j in range(3)], contacts=jitter, events=events,
               last_sample=max(v for v in phases(rx) if v is not None)+STEP*p.n+max(out["boot"]),
               echo=fall+max(out["boot"]), observed=answer, expected=p.answers())
    return out


def skew_controls(runner):
    p = options.singleton(1, 1)
    sessions = [trial(runner, "skew-"+kind, p, kind) for kind in ("early", "late", "edge", "beyond")]
    good, wrong = sessions[-2:]
    require(wrong["paths"] == [7, 21, 1] and good["packets"] == wrong["packets"],
            "Expected one over-budget path and no change in the packets")
    return sessions


def skew_small(runner):
    rows = (options.singleton(options.WAIVE, 0), options.singleton(1, 2),
            options.singleton(1, 3, 2), options.singleton(3, 3))
    return [trial(runner, f"skew-case-{i}", p, 991+i) for i, p in enumerate(rows)]


def skew_plans(runner):
    early, offset, prior = [
        trial(runner, "skew-"+name, options.example(win=True, earlier=earlier), kind)
        for name, kind, earlier in (("same", "early", False), ("offset", 7001, False),
                                     ("prior", 7001, True))]
    require(early["observed"] == offset["observed"], "Delay changed the assignment")
    require(all(offset[k] == prior[k] for k in ("programs", "live", "packets", "paths", "wall")),
            "Different witness replies")
    require(offset["echo"]-prior["echo"] == CLEAR*(options.TARGET-options.EARLY),
            "Different timing displacement")
    return [early, offset, prior]


def extended():
    """Twelve requirements, with the same guaranteed conflicts, shuffled per row."""
    rng = Random(2264)
    a, b = options.example(win=True).offers
    tables = [[], []]
    for left, right in zip(a, b, strict=True):
        row = list(zip(left, right, strict=True))
        row.extend(rng.choice(((1, 3), (2, 2), (3, 3), (-1, 1), (3, -1))) for _ in range(4))
        rng.shuffle(row)
        for i, part in enumerate(zip(*row, strict=True)):
            tables[i].append(part)
    return options.Program(tuple(map(tuple, tables)))


def skew_large(runner):
    return [trial(runner, "skew-large", extended(), 2278)]
