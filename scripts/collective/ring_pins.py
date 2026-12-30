"""Run the phase compiler on four simultaneous ports with two clock rates."""
from hashlib import sha256
from itertools import product

from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_transport import Code, Opcode, bits_left
from streaming_wire_cases import require

from . import bank
from .feedback import FIRST
from .feedback_pins import PERIODS, START, export, programs
from .lanes import TAG, inspect
from .programs import HALT, binary, bits
from .ring import COMMANDS, KEEP, LEFT, RIGHT, BOTH, SWAP, MERGE, Ring

X = bank.Tap(0, 0), bank.Tap(1, 0)
U = (bank.Tap(2, 0),)
V = (bank.Tap(3, 0),)
WIRES = (U, ()), (U, ()), (X, V), (X, U)


def images(m):
    """The same data ports and C. Change only the high duration of E."""
    first, second, c, _ = programs()
    start = Instruction("drive_wait", pins=Pins(), guard=Guard(1, 1))
    e = lower([start, Instruction("stream", Cell(low_cycles=1, high_cycles=8*m,
               high_enabled=1), Guard(3, 2)), HALT], idle_enabled=1)
    return first, second, c, e


def schedule(g, frames):
    """Counts and a fixed release deadline independent of both streams.

    Beyond the data, X is low. V is high for at most two consecutive
    tests. C will match within eight ticks, then U is high four ticks
    later. This bounds gaps including the initial partial interval.
    """
    n = g.length(frames)
    budgets = tuple((4*n+p-1)//p+1 for p in (6, g.period))
    prefix = g.counted("1"*(g.n-1), FIRST)[2]
    lower = [a+frames*b for a, (b, _) in zip(prefix, g.bounds(), strict=True)]
    c, e = (a-b for a, b in zip(budgets, lower, strict=True))
    require(min(c, e) > 0, "Expected a drain")
    return budgets, START//2 + 4*n + max(8*c+5, (g.period+12)*e+g.period+1)


def duplex(plan, word):
    n = len(word)
    plan.add(245, Opcode.EXCHANGE64, tag=TAG, tx_offset=0, data=bits_left(bits(word[:64])))
    for i in range(0, n, 32):
        start = min(n, i+64)
        plan.add(517+8*i, Opcode.EXCHANGE32 if start < n else Opcode.EXCHANGE0,
                 tag=TAG, tx_offset=start, rx_ack=i,
                 data=bits_left(bits(word[start:start+32])) if start < n else 0)
    plan.add(plan.end, Opcode.EXCHANGE0, tag=TAG, tx_offset=n, rx_ack=n)
    plan.add(plan.end, Opcode.RELEASE, tag=TAG)


def load(images, pair, budgets, close):
    scripts = bank.plans(images)
    n = len(pair[0])
    require(n == len(pair[1]) and n >= 64, "Expected two full first offers")
    bank.launch(scripts, (n, n, *budgets), 0)
    for p, w in zip(scripts[:2], pair, strict=True):
        duplex(p, w)
    for p in scripts[2:]:
        bank.close(p, TAG, close)
    ticks = max(p.end*k for p, k in zip(scripts, PERIODS, strict=True))
    return scripts, ticks + ticks % 2


def pulses(pair, period, budgets, length):
    """Separate prediction by scheduling just the observed guard matches."""
    size = length-START//2
    end = 4*len(pair[0])
    require(end < size, "No time for the drain")
    raw = bytearray(size)
    for j, (a, b) in enumerate(zip(*pair, strict=True)):
        if a == b == "1":
            raw[4*j:4*j+3] = bytes([1])*3
    u, v = bytearray(size), bytearray(size)
    u[:8], v[:6] = bytes([1])*8, bytes([1])*6
    c, e = 6, 4
    seen = [0, 0]
    for t in range(size):
        if t == end:
            before = tuple(seen)
        if raw[t]:
            continue
        if t >= c and seen[0] < budgets[0] and not v[t]:
            seen[0] += 1
            c = t+6
            span = 4 if seen[0] < budgets[0] else size-t-4
            u[t+4:t+4+span] = bytes([1])*span
        if t >= e and seen[1] < budgets[1] and u[t]:
            seen[1] += 1
            e = t+period
            span = 2 if seen[1] < budgets[1] else 1
            v[e:e+span] = bytes([1])*span
    require(tuple(seen) == budgets and all(x < y for x, y in zip(before, seen, strict=True)),
            "Wait count failed to protect the data or drain by the deadline")
    return raw, u, v, before, (c-2, e)


def session(runner, name, g, pair, budgets, close):
    chips = images(g.m)
    scripts, length = load(chips, pair, budgets, close)
    n = len(pair[0])
    raw, u, v, counts, ends = pulses(pair, g.period, budgets, length//2)
    stops = [START+8*n-1]*2 + [START//2+t for t in ends]
    require(max(stops[2:]) < close, "Fixed close is too early")
    traces, logs, report = bank.execute(runner, name, chips, WIRES, scripts, length,
                                        periods=PERIODS)
    for tr, stop, log in zip(traces, stops, logs, strict=True):
        require(tr.stops() == [stop], f"Unexpected halt {tr.stops()} vs {stop}")
        inspect(log)
        require(all(r.valid and r.code == Code.ACCEPTED for r in log), "Refusal")
    for i, other in ((2, v), (3, u)):
        samples = traces[i].column(19)[START//2:]
        expect = bytes(a+2*b for a, b in zip(raw, other, strict=True))
        require(samples == expect, f"Wrong waveform at guard {i}")
    a, b = (export(log, n) for log in logs[:2])
    require(a == b == binary(u[:4*n:4]), "Different host or sample stream")
    report.update(periods=PERIODS, stops=stops, budgets=budgets, counts=counts, close=close,
                  m=g.m, symbols=n, tx_sha256=[sha256(w.encode()).hexdigest() for w in pair],
                  rx_sha256=sha256(a.encode()).hexdigest())
    return a, report


def trial(runner, name, g, ops):
    pair = g.ports(ops)
    budgets, close = schedule(g, len(ops))
    rx, report = session(runner, name, g, pair, budgets, close)
    final, expected, hits = g.counted(g.send(ops)[1:], FIRST)
    answers = tuple(g.trace(ops))
    require(g.decode(rx) == answers and final == g.point(answers[-1]), "Incorrect phase")
    require(expected == rx[1:] and hits == report["counts"], "Raw history disagrees")
    report.update(ops=ops, states=answers)
    return report


def ring(runner):
    small, large = Ring(1), Ring(32)
    return [trial(runner, "ring-four", small, small.compile((2, 0, 3, 0))),
            trial(runner, "ring-top", large, (SWAP, BOTH, SWAP, RIGHT, LEFT, KEEP, MERGE))]


def ring_large(runner):
    g = Ring(32)
    seen, reports = set(), []
    for i, ops in enumerate(g.batches()):
        result = trial(runner, f"ring-tour-{i}", g, ops)
        seen.update(zip((g.m, *result["states"][:-1]), ops, strict=True))
        reports.append(result)
    require(seen == set(product(g.states, COMMANDS)), "Missing state/operation pairs")
    return reports
