"""Programmable transformations of three stored phases.

A single TX chip selects one of 24 maps at each position. A guard
stores the state on a nine-clock cycle. Two receivers identify the
new state by the positions of the release pulses.
"""
from itertools import product

from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_transport import MAX_BITS, Opcode, bits_left
from streaming_wire_cases import require
from .clocked import Port, boot
from .lanes import TAG, inspect
from .line import read
from .programs import HALT, binary, bits
from .slots import Schedule, together
from .two_line import LAUNCH
from .wires import Network, open_drain

PHASES = (0, 4, 8)


def oriented(f):
    """At most one strict descent around the circle, including wraparound."""
    return sum(x > y for x, y in zip(f, f[1:]+f[:1])) <= 1


def action(phase, bit, k, p):
    """K-1 data clocks, then one released boundary."""
    for active in [bit]*(k-1)+[True]:
        phase = phase-1 if phase else p-1 if active else 0
    return phase


def layers(lead=False, phases=PHASES, k=4, p=9):
    """One representative per image tuple at each exact symbol length."""
    operations = list(product(range(len(phases)), repeat=len(phases)))
    target = {tuple(phases[i] for i in op): op for op in operations}
    moves = [tuple(action(q, bit, k, p) for q in range(p)) for bit in (0, 1)]
    current = {phases: ""}
    while True:
        yield {target[v]: w for v, w in current.items() if v in target}
        after = {}
        for state, word in current.items():
            for b, lookup in enumerate(moves):
                if lead and not word and b:
                    continue
                after.setdefault(tuple(lookup[i] for i in state), word+str(b))
        current = after


def library(lead=False):
    active = {op for op in product(range(3), repeat=3) if oriented(op)}
    for n, layer in enumerate(layers(lead)):
        require(n <= 17+lead and set(layer) <= active, "Unexpected reachable maps")
        if set(layer) == active:
            require(n == 17+lead, "Found an earlier complete layer")
            return dict(sorted(layer.items()))


def tour():
    """Euler circuit in the multigraph with edges (source, operation)."""
    ops = library()
    unused = [list(reversed(ops)) for _ in PHASES]
    path = [(0, None)]
    reverse = []
    while path:
        at, op = path[-1]
        if unused[at]:
            f = unused[at].pop()
            path.append((f[at], f))
        else:
            path.pop()
            if op is not None:
                reverse.append(op)
    return reverse[::-1]


def transitions(ops):
    q = 0
    for op in ops:
        yield q, op, op[q]
        q = op[q]


def programs(lead=False, shift=0):
    a = lower([Instruction("drive_wait", pins=Pins(enabled=1), guard=Guard(1, 0)),
               Instruction("stream", Cell(low_cycles=1, high_cycles=2, transmit=True,
               tx_enable_mode=True)), HALT])
    c = lower([Instruction("drive_wait", pins=Pins(), guard=Guard(2, 0)),
               Instruction("stream", Cell(low_cycles=2, high_cycles=5, high_enabled=1),
               Guard(1, 1)), HALT])
    launch = Instruction("pulse", Cell(low_cycles=15+shift, high_cycles=1,
                                       low_enabled=1, high_enabled=1))
    d = [lower([launch, Instruction("stream", Cell(low_cycles=60+i+4*lead,
         high_cycles=7-i, receive=True)), HALT]) for i in (0, 4)]
    return a, c, *d


def predict(word, n, budget, shift, period):
    x = [0]*4 + [1]
    for v in word:
        x.extend([int(v)]*3 + [1])
    end = len(x)
    events = []
    t = 5
    while len(events) < budget:
        while t < end and not x[t]:
            t += 1
        events.append(t)
        t += 9
    samples = [[5+period*(i+1)+tap+shift for i in range(n)] for tap in (3, 7)]
    stops = (end-1, events[-1]+8, samples[0][-1]+10, samples[1][-1]+6)
    size = max(stops)+2
    x.extend([1]*(size-end))
    g = [0]*size
    for e in events[:-1]:
        g[e+8:e+11] = [1]*3
    g[events[-1]+8:] = [1]*(size-events[-1]-8)
    g[:18+shift] = [0]*(18+shift)
    return list(zip(g, x, strict=True)), events, samples, stops


def resolve(t, pads):
    a, c, u, v = pads
    g = open_drain((c, u, v), 1)
    x = open_drain((a,), 1)
    return g, x | (g << 1), g, g


def plans(ports, word, n, period, budget):
    tx, helper, u, v = data = [Schedule(p) for p in ports]
    for i, plan in enumerate(data):
        plan.add(493 if i >= 2 else 0, Opcode.START, expected_generation=1,
                 bit_count=(len(word), budget, n, n)[i])
    for i in range(0, len(word), 64):
        tx.add(245 if not i else 405+4*i, Opcode.EXCHANGE64, tag=TAG,
               tx_offset=i, data=bits_left(word[i:i+64]))
    for reader in (u, v):
        for i in range(0, n, 32):
            reader.add(max(reader.end, LAUNCH + period*min(i+32, n)-60),
                       Opcode.EXCHANGE0, tag=TAG, rx_ack=i)
        reader.add(reader.end, Opcode.EXCHANGE0, tag=TAG, rx_ack=n)
    for plan in (tx, helper, u, v):
        plan.add(max(plan.end, LAUNCH+12*budget+20), Opcode.RELEASE, tag=TAG)
    return data


def run(runner, label, operations, *, lead=True, tail=True, shift=1, errors=()):
    table = library(lead)
    n, period = len(operations), 4*(17+lead)
    word = bits("".join(table[op] for op in operations) + ("0" if tail else ""))
    budget = (n*period + 8)//9 + 1
    require(0 < n and max(len(word), budget) <= MAX_BITS, "Impossible length")
    wires, events, samples, ends = predict(word, n, budget, shift, period)

    def check(t, replies):
        if t >= LAUNCH:
            g, x = wires[min(t-LAUNCH, len(wires)-1)]
            raw = [r["edge_inputs"] for r in replies]
            require(raw == [g, x | (g << 1), g, g], f"Wrong drives at tick {t-LAUNCH}")
        else:
            require(replies[0]["edge_inputs"] == 1, "False launch")

    with runner("cycle-"+label, 4, scripted=True) as (chips, _, report):
        images = programs(lead, shift)
        ports = [Port(boot(c, im)) for c, im in zip(chips, images, strict=True)]
        net = Network(chips, resolve)
        scripts = plans(ports, word, n, period, budget)
        replies = together(net, scripts, observe=check)
        packets = list(map(inspect, replies))
        done = {i: t-LAUNCH for t, i in net.completions}
        require(len(net.completions) == 4 and done == dict(enumerate(ends)),
                f"Unexpected halts {done} vs {ends}")
        for i, r in enumerate(replies[0][1:-1]):
            require(r.tx_accepted == min(len(word), 64*(i+1)), "TX credit")
        response = [read(r, n) for r in replies[2:]]
        for values, taps in zip(response, samples, strict=True):
            require(values == [bool(wires[t][0]) for t in taps], "Wrong sample times")
        actual = [x + 2*y for x, y in zip(*response, strict=True)]
        expected = [q for _, _, q in transitions(operations)]
        wrong = [i for i, (x, y) in enumerate(zip(expected, actual, strict=True)) if x != y]
        require(wrong == list(errors), f"Unexpected errors at {wrong}")
        report.update(ticks=min(net.edges), programs=[p.words for p in images], packets=packets,
                      shift=shift, lead=lead, tail=tail, tx=binary(word), period=period, budget=budget,
                      operations=operations, events=events, samples=samples, stops=done,
                      states=actual, target=expected, errors=wrong)
    return report


def cycle(runner):
    order = tour()
    require(len(order) == len(set(transitions(order))) == 72, "Incomplete circuit")
    return [run(runner, "tight", order, lead=False, tail=False, shift=0),
            run(runner, "wide", order)]


def cycle_controls(runner):
    order = tour()
    return [run(runner, "late", order, lead=False, tail=False, errors=(41, 71)),
            run(runner, "pad", order, lead=False, errors=(41,)),
            run(runner, "prefix", order, tail=False, errors=(71,)),
            run(runner, "first", order, shift=0),
            run(runner, "last", order, shift=2)]
