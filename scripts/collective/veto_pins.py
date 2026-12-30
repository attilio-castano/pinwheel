"""A clocked NOR network on the waiting instruction. Read activity in BUSY."""
from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import Code
from streaming_wire_cases import require

from . import alignment_pins as parallel, bank, remoteness, veto
from .alignment_pins import FIRST, STEP
from .booking_pins import script
from .feedback_pins import export
from .lanes import TAG, inspect
from .programs import HALT, binary


def disconnected(wires):
    """Audit the electrical nets. Reusing a driver joins the whole line."""
    seen = {}
    for pair in wires:
        for line in pair:
            key = frozenset((d.chip, d.pin) for d in line)
            require(len(key) == len(line), "Duplicate output on one net")
            for output in key:
                require(seen.setdefault(output, key) == key, "Overlapping passive buses")
    return len(set(seen.values()))


def links(graph, owners, lag, wire_lag, watch):
    """Three output pins per state bit. Reading a pin alone costs one copy."""
    offset = 1+len(owners)
    free = [0]*len(graph)

    def copy(w, delay):
        pin = free[w]
        require(pin < 3, "More than three separate veto buses")
        free[w] += 1
        return bank.Tap(offset+w, pin, delay)

    pulse = (bank.Tap(0, 0), bank.Tap(0, 1))
    sample = () if watch is None else (copy(watch, 0),)
    wires = [(sample, ())]+[((), ())]*len(owners)
    for v, row in enumerate(graph):
        sensors = tuple(bank.Tap(k+1, 0, wire_lag) for k, (w, _) in enumerate(owners) if w == v)
        wires.append((tuple(copy(w, lag) for w in row)+sensors, pulse))
    return wires, free, disconnected(wires)


def schedule(graph, owners, n, initial):
    source = parallel.images()[0]
    gate = Cell(low_cycles=4, high_cycles=1, low_enabled=7)
    chip = lower([Instruction("stream", gate, Guard(3, 3)), HALT])
    offset = 1+len(owners)
    ports = [source]*offset+[chip]*len(graph)
    hosts = bank.plans(ports)
    clock = veto.clock(n)
    bank.launch(hosts[:offset], [len(clock)]*offset, 0)
    script(hosts[0], clock, STEP, True, overlap=True)
    for k, (_, word) in enumerate(owners):
        script(hosts[k+1], word+"1"*(len(clock)-n), STEP, True, overlap=True)
    for h, t in zip(hosts[offset:], veto.eligibility(initial), strict=True):
        bank.launch([h], [n+1], t-95)
        bank.close(h, TAG, veto.fall(n, 0)+8)
    return ports, hosts


def trial(runner, name, graph, *, n=None, owners=(), lag=0, wire_lag=0, initial=None,
          watch=None, game=True, wrong=None):
    m = remoteness.size(graph)
    n = m+1 if n is None else n
    initial = (False,)*m if initial is None else initial
    enables = veto.combine(m, n, owners)
    offset = len(owners)+1
    wires, copies, nets = links(graph, owners, lag, wire_lag, watch)
    ports, hosts = schedule(graph, owners, n, initial)
    length = max(h.end for h in hosts)
    waves, events, measured = veto.predict(graph, owners, enables, initial, lag, wire_lag, length)
    states = remoteness.history(graph, enables, (False,)*m if game else initial)
    expected = tuple(map(sum, zip(*states)))
    if wrong is None:
        require(measured == expected, "Pulse prediction differs from expected activity")
        for v, hits in enumerate(measured):
            require(events[v][:hits] == [veto.PULSE+8*j for j in range(n) if states[j][v]],
                    "Wrong feedback event")
    else:
        require(measured == wrong and measured != expected, "Control failed to distinguish")
    traces, logs, result = bank.execute(runner, name, ports, wires, hosts, length, joined=True)
    total = len(veto.clock(n))
    received, stops = [], []
    for k, (tr, log, wave) in enumerate(zip(traces, logs, waves, strict=True)):
        inspect(log)
        require(all(r.valid and r.code == Code.ACCEPTED for r in log), "Command failed")
        actual = tr.column(16, before=True)
        if actual != wave:
            t = next(t for t, (a, b) in enumerate(zip(actual, wave, strict=True)) if a != b)
            raise RuntimeError(f"Chip {k} clock {t} enables {actual[t]}, expected {wave[t]}")
        require(len(tr.stops()) == 1, "Expected one completion")
        stop = tr.stops()[0]
        if k < offset:
            require(stop == FIRST+8*total-3, "Stalled TX")
            reply = export(log, total)
            require(reply == binary(b & 1 for b in tr.column(19)[FIRST+1:FIRST+1+8*total:8]),
                    "Capture error")
            received.append(reply)
        else:
            bank.receipt(log, TAG)
            require(stop == events[k-offset][-1]+4, "BUSY timing error")
            stops.append(stop)
    decoded = tuple(veto.count(n, t) for t in stops)
    require(decoded == measured, "Lossy activity report")
    if watch is not None and wrong is None:
        require(received[0][1:1+n] == binary(not row[watch] for row in states), "Wrong observed bit")

    labels, intended, choices = (), (), ()
    if game:
        require(n > m and all(row == enables[0] for row in enables), "Wrong game horizon or permission")
        intended, moves = remoteness.solve(graph, enables[0], extra=n-m-1)
        labels = tuple(remoteness.read(c, n) for c in decoded)
        if wrong is None:
            choices = remoteness.check_moves(graph, enables[0], labels)
            require(labels == intended and choices == moves, "Wrong strategy")
        else:
            require(labels != intended, "Control gave the right labels")
    result.update(moves=graph, permits=owners, steps=n, bits=total, lag=lag, wire_lag=wire_lag,
                  copies=copies, nets=nets, initial=initial, observed=watch, rx=received,
                  stop=stops, active=decoded, expected=expected, matches=events, labels=labels,
                  intended=intended, strategy=choices, wall=length+max(result["boot"]),
                  commands=sum(1+len(im.words)+len(q) for im, q in zip(ports, logs, strict=True)))
    return result

BRANCH = ((), (0,), (1,), (2,), (3,), (5,), (1, 5), (1, 3, 6), (3, 2, 4))
CYCLE = ((), (0,), (0, 3), (2,))


def positions(runner):
    return [
        trial(runner, "veto-allow", CYCLE, owners=((0, "11111"), (0, "11111")), watch=2),
        trial(runner, "veto-cancel", CYCLE, owners=((0, "11111"), (0, "00000")), watch=2),
        trial(runner, "veto-margin", CYCLE, owners=((0, "11111"), (0, "00000")),
              lag=4, wire_lag=6, watch=2),
        trial(runner, "veto-branches", BRANCH, watch=8),
        trial(runner, "veto-switch", BRANCH, owners=((0, "0"*10),), lag=4, wire_lag=6, watch=6),
        trial(runner, "veto-withhold", ((0,), (), (1,)), owners=((0, "0000"), (1, "0000"),
              (2, "0000")), watch=1),
        trial(runner, "veto-long", ((),)+tuple((i,) for i in range(63)), watch=63),
    ]


def position_controls(runner):
    return [
        trial(runner, "veto-first", ((0,), ()), initial=(True, False), watch=0, wrong=(1, 3)),
        trial(runner, "veto-expire", ((0,), (), (1,)), lag=5, watch=0, wrong=(3, 4, 3)),
        trial(runner, "veto-stale", CYCLE, owners=((0, "00000"),), watch=2, wire_lag=7,
              wrong=(5, 1, 1, 4)),
    ]


def pulses(runner):
    """Outside the recovery theorem, distinct seeds can have identical hit totals."""
    ring = tuple(((i+1) % 9,) for i in range(9))
    return [
        trial(runner, "veto-ring0", ring, n=18, initial=(True,)+(False,)*8, watch=0, game=False),
        trial(runner, "veto-ring1", ring, n=18, initial=(False, True)+(False,)*7, watch=0,
              game=False, lag=4),
        trial(runner, "veto-dynamic", BRANCH, n=72, owners=((0, "110010"*12), (0, "101"*24),
              (5, "100"*24), (8, "10011100"*9)), lag=4, wire_lag=6, watch=8, game=False),
    ]
