"""Run a sequence of mathematical closures on unmodified duplex and guard cells.

The two trips share the same data output. Spare TX pins form the clocks.
RX returns all states to every owner and all intermediate group values once.
"""
from streaming_ready_compile import Cell
from streaming_wire_cases import require

from . import bank, contexts, guard_array, veto_pins
from .booking_pins import script
from .feedback_pins import START
from .guard_array import Detector, stream
from .lanes import TAG
from .programs import binary

FIRST = 352
STEP = 8


def readers(p):
    """Assign low durations and RX wires. Pad only if there are too few ports."""
    banked = [5]*max(p.m*p.owners, (p.k+1)//2)
    banked += [1]*max(p.k, (p.m+1)//2)+[3]*((p.m+1)//2)
    result = [(5, i) for i in range(p.m)]  # per owner, contiguous
    other = [(1, p.m+b) for b in range(p.k)]
    other += [(low, None) for low, used in ((5, p.m*p.owners), (1, p.k), (3, 0))
              for _ in range(banked.count(low)-used)]
    pad = max(0, p.owners*len(p.taps)-len(banked))
    other += [(3, None)]*pad
    rest = iter(other)
    lanes = []
    for _ in range(p.owners):
        lanes.extend(result)
        lanes.extend(next(rest) for _ in range(len(p.taps)-p.m))
    return tuple(lanes+list(rest))


def words(p, rx):
    tx = p.transmit()
    return tx+("1"*p.n+"0",)*(len(rx)-len(tx))


def phases(rx):
    return tuple(FIRST+low-4 for low, _ in rx)


def detectors(p):
    """One initial sink per unselected state. B starts inhibited by its clock."""
    cold = Detector(FIRST-10, p.n+1, match=3)
    hot = Detector(FIRST-2, p.n+1, match=3)
    seen = set(p.seed)
    for i, _ in p.taps:
        yield cold
        yield cold if i in seen else hot
        seen.add(i)


def times(p):
    """First blank, first clamp cycle and final clamp boundary, all pre-edge."""
    end = FIRST+STEP*p.n
    return end, end+2, end+2+STEP*(p.n+1)


def layout(p, rx, *, lag=0, skew=0, back=0):
    """Delay guard outputs on the way to guards or RX, or one permit source."""
    require(all(type(t) is int and 0 <= t <= 4 for t in (lag, skew, back)), "Delay range")
    tx = len(rx)
    clamp = tx+2*len(p.taps)
    clocks = {d: [j for j, (low, _) in enumerate(rx) if low == d] for d in (1, 3, 5)}
    incoming = [[] for _ in range(p.m+p.k)]
    for j, (a, b) in enumerate(p.taps):
        incoming[p.m+b].append(tx+2*j)
        incoming[a].append(tx+2*j+1)

    def line(i, delay):
        if i is None:
            return ()
        sensors = (1, 3) if i < p.m else (5,)
        v = i if i < p.m else i-p.m
        return ((bank.Tap(clamp+i//3, i % 3),)
                + tuple(bank.Tap(clocks[d][v//2], 1+v % 2) for d in sensors)
                + tuple(bank.Tap(j, 0, delay) for j in incoming[i]))

    wires = [(line(i, back), ()) for _, i in rx]
    for j, (a, b) in enumerate(p.taps):
        permit = tuple(bank.Tap(owner*len(p.taps)+j, 0, skew if owner else 0)
                       for owner in range(p.owners))
        wires.extend([(line(a, lag), permit), (line(p.m+b, lag), permit)])
    wires.extend([((), ())]*((p.m+p.k+2)//3))
    return wires, veto_pins.disconnected(wires)


def masks(low):
    return (0, 6) if low == 3 else (6, 0)


def program(p, rx):
    ports = []
    for lo, _ in rx:
        left, right = masks(lo)
        ports.append(stream(Cell(low_cycles=lo, high_cycles=7-lo, low_enabled=left,
                                 high_enabled=right, transmit=True, receive=True, tx_enable_mode=True)))
    tx, guards = len(rx), tuple(detectors(p))
    ports.extend(g.port() for g in guards)
    clamp = stream(Cell(low_cycles=5, high_cycles=2, low_enabled=7))
    ports.extend([clamp]*((p.m+p.k+2)//3))
    hosts = bank.plans(ports)
    bank.launch(hosts[:tx], [p.n+1]*tx, 0)
    for word, h in zip(words(p, rx), hosts[:tx], strict=True):
        script(h, word, STEP, True, overlap=True)
        h.frames = [(t+FIRST-1-START, req, n) for t, req, n in h.frames]
    _, begin, last = times(p)
    for j, g in enumerate(guards, tx):
        bank.launch([hosts[j]], [g.cells], g.f-90)
        bank.close(hosts[j], TAG, last+8)
    for h in hosts[tx+len(guards):]:
        bank.launch([h], [p.n+1], begin-92)
        bank.close(h, TAG, last+8)
    return ports, hosts


def predicted(p, rx, wires, length):
    """Make the unguarded waveforms and resolve the cyclic part from its hits."""
    start = FIRST-1
    sources = []
    for (lo, _), data in zip(rx, words(p, rx), strict=True):
        left, right = masks(lo)
        w = bytearray(length)
        at = start-START+92
        w[at:start] = bytes([left])*(start-at)
        for j, x in enumerate(data):
            bit = int(x == "0")
            t = start+STEP*j
            w[t:t+STEP] = bytes([bit+left]*lo+[bit+right]*(7-lo)+[left])
        sources.append(w)

    end, begin, last = times(p)
    clamp = bytearray(length)
    # The initial boundary is already low. Each high starts L+1 ticks later.
    clamp[begin:last+1] = bytes([7]*6+[0, 0])*(p.n+1)+bytes([7])
    sinks = [clamp]*((p.m+p.k+2)//3)
    waves, events, falls, replies = guard_array.predict(
        wires, length, sources, tuple(detectors(p)), sinks, phases(rx), STEP, p.n+1, last)
    return waves, events, [end+6]*len(rx)+falls+[last]*len(sinks), replies


def schedule(p, hits):
    end = times(p)[0]
    for tap in p.taps:
        for d in (0, 1):
            data = [FIRST+STEP*j+4*d for j, row in enumerate(hits) if tap in row[d]]
            yield data+[end+STEP*(j+1) for j in range(p.n+1-len(data))]


def expected(p, rx, states, groups):
    for _, v in rx:
        if v is None:
            yield "0"*(p.n+1)
        elif v < p.m:
            yield binary(row[v] == "0" for row in states)
        else:
            yield "1"+"".join(row[v-p.m] for row in groups)


def observations(p, replies):
    """Decode through RX alone, without the hidden application states."""
    return tuple(tuple(binary(s[j] == "0" for s in replies[i:i+p.m]) for j in range(p.n+1))
                 for i in range(0, len(p.taps)*p.owners, len(p.taps)))


def trial(runner, name, p, *, wrong=None, **delays):
    rx = readers(p)
    wires, nets = layout(p, rx, **delays)
    ports, hosts = program(p, rx)
    states, groups, hits = p.history()
    matches = list(schedule(p, hits))
    want = tuple(expected(p, rx, states, groups))
    require(observations(p, want) == (states,)*p.owners, "Inconsistent state decoder")
    waves, events, stops, replies = predicted(p, rx, wires, max(h.end for h in hosts))
    if wrong is None:
        require(matches == events and want == replies, "Unexpected closure or timing")
    else:
        require((events, replies) == wrong and observations(p, replies) != (states,)*p.owners,
                "Control did not show the predicted wrong answer")
    report = guard_array.check(runner, name, ports, wires, hosts, phases(rx), STEP, p.n+1,
                               waves, stops, replies)
    report.update(shape=(p.m, p.k), lanes=len(p.taps), owners=p.owners, steps=p.n,
                  taps=p.taps, delay=delays, read=rx, nets=nets, tx=len(rx),
                  tx_bits=len(rx)*(p.n+1), words=words(p, rx), seed=sorted(p.seed),
                  expected=states, groups=groups, matches=events, observed=observations(p, report["live"]),
                  decision=times(p)[0]+1+max(report["boot"]))
    return report

def closures(runner):
    """Full inference cascade compared with the same board and one new fact."""
    answer = []
    for name, stop in (("infer", False), ("inhibit", True)):
        p = contexts.inference(5, stop)
        seed = "1100000"
        for rows in p.offers:
            solo = contexts.Program(p.m, p.k, p.taps, p.seed, (rows,))
            require(solo.history()[0] == (seed,)*6, "One owner could derive a fact")
        row = trial(runner, "context-"+name, p)
        want = tuple(seed if stop else "1"*(i+2)+"0"*(5-i) for i in range(6))
        require(row["observed"] == (want, want), "Unexpected cascade")
        answer.append(row)
    a, b = answer
    require(all(a[k] == b[k] for k in ("programs", "taps", "decision", "wall", "read", "nets",
                                      "commands", "seed", "tx_bits")), "Changed board")
    require(sum(x != y for x, y in zip("".join(a["words"]), "".join(b["words"]), strict=True)) == 1,
            "Changed more than one fact")
    return answer


def disjunctions(runner):
    """Twelve pairs, tested one per step. All incident permissions are public here."""
    results = []
    for name, extra in (("no", set()), ("last", {23})):
        seed = set(range(0, 24, 2)) | extra
        p = contexts.trigger(12, 12, seed)
        want = contexts.vector(25, seed | ({24} if extra else set()))
        row = trial(runner, "context-"+name, p)
        require(row["expected"] == (contexts.vector(25, seed),)*12+(want,), "Trigger result")
        require((row["lanes"], p.m, p.k, row["tx"]) == (50, 25, 26, 100), "Trigger cost")
        results.append(row)
    return results


def one_hop(runner):
    """The same visible seed. In both layouts position 0 needs its old value."""
    results = []
    for s, p in ((1, 12), (3, 4)):
        plan = contexts.rotate(12, p, {3, 8, 11})
        row = trial(runner, f"context-store-{s}", plan)
        require((row["lanes"], plan.m, plan.n) == (2*(12+s), 12+s, p+1), "Sweep cost")
        require(row["expected"][-1][:12] == contexts.vector(12, {0, 3, 4, 8, 9, 11}), "Two-hop leak")
        results.append(row)
    return results

def context_boot(runner):
    p = contexts.pooled(1, 1, set(), [[set()], [set()]])
    return [trial(runner, "context-dark", p)]


def context_controls(runner):
    dark = contexts.pooled(1, 1, set(), [[set()], [set()]])
    yes = contexts.pooled(1, 1, {0}, [[set()], [set()]])
    blocked = contexts.pooled(2, 1, {0}, [[set()], [{(0, 0)}]])
    return [
        trial(runner, "context-return", dark, back=1),
        trial(runner, "context-late-return", dark, back=2, wrong=(
            [[368, 376], [356, 368]], ("00", "00", "10", "00"))),
        trial(runner, "context-late-state", yes, lag=1, wrong=(
            [[352, 368], [356, 368]], ("01", "01", "11", "00"))),
        trial(runner, "context-permit", blocked, skew=1),
        trial(runner, "context-late-permit", blocked, skew=2, wrong=(
            [[352, 368], [368, 376], [368, 376], [368, 376]],
            ("00", "10", "00", "10", "11", "00"))),
    ]
