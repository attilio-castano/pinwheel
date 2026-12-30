"""Read all state transitions in time, including the empty-set case.

The alternative to the slow veto clearing train here is a delayed
unguarded command. One such stream holds three state buses low.
Each bus can serve arbitrarily many transition guards.
"""
from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import Code
from streaming_wire_cases import require

from . import alignment_pins as parallel, bank, relations, veto, veto_pins
from .alignment_pins import FIRST, STEP
from .booking_pins import script
from .feedback_pins import export
from .lanes import TAG, inspect
from .programs import HALT, binary
from .veto import PULSE, STRIDE


def clear(n):
    return PULSE+STEP*n+2


def fall(n, credit):
    require(0 <= credit <= n, "Bad activity")
    return clear(n)+STRIDE*(n-credit)+4


def count(n, t):
    h, f = divmod(fall(n, 0)-t, STRIDE)
    require(not f and 0 <= h <= n, "Not a completion time")
    return h


def clamps(n):
    """Hold from clear−4 through clear+7n inclusive, in eight-clock cells."""
    return (4+STRIDE*n+7)//8


def program(net):
    source = parallel.images()[0]
    gate = Cell(low_cycles=4, high_cycles=1, low_enabled=7)
    sink = Cell(low_cycles=6, high_cycles=1, low_enabled=7, high_enabled=7)
    guard = lower([Instruction("stream", gate, Guard(3, 2)), HALT])
    clamp = lower([Instruction("stream", sink), HALT])
    r, l = len(net.observe), len(net.links)
    ports = [source]*r+[guard]*l+[clamp]*((net.size+2)//3)
    hosts = bank.plans(ports)
    n = net.n
    bank.launch(hosts[:r], [n+1]*r, 0)
    for h, word in zip(hosts[:r], net.words(), strict=True):
        script(h, word, STEP, True, overlap=True)
    for h, t in zip(hosts[r:r+l], veto.eligibility(net.initial()), strict=True):
        bank.launch([h], [n+1], t-95)
        bank.close(h, TAG, fall(n, 0)+8)
    for h in hosts[r+l:]:
        first = clear(n)-4
        bank.launch([h], [clamps(n)], first-92)
        bank.close(h, TAG, first+8*clamps(n)+8)
    return ports, hosts


def layout(net, lag, skew, back):
    def check(i, limit):
        require(type(i) is int and 0 <= i <= limit, "Delay beyond control cases")

    check(lag, 5)
    check(skew, 7)
    check(back, 2)
    r, l = len(net.observe), len(net.links)
    labels = []
    k = 0
    for group in net.controls:
        labels.append((bank.Tap(k, 1),)+tuple(
            bank.Tap(k+i, 0, skew if i else 0) for i in range(len(group))))
        k += len(group)
    incoming = [[] for _ in range(net.size)]
    for i, (_, v, _) in enumerate(net.links):
        incoming[v].append(r+i)

    def line(v, delay):
        if v is None:
            return tuple(bank.Tap(r+i, 1, delay) for i in range(l))
        hold = bank.Tap(r+l+v//3, v % 3, min(delay, 4))
        return (hold,)+tuple(bank.Tap(i, 0, delay) for i in incoming[v])

    wires = [(line(v, back), ()) for v in net.observe]
    wires.extend((line(u, lag), labels[c]) for u, _, c in net.links)
    wires.extend([((), ())]*((net.size+2)//3))
    return wires, veto_pins.disconnected(wires)


def expected(net, wires, length):
    """Independent clock model. Do not use the closure or the expected result."""
    r, l = len(net.observe), len(net.links)
    n = net.n
    waves = [parallel.tx_drive(FIRST, word, length) for word in net.words()]
    first = clear(n)-4
    last = first+8*clamps(n)
    sinks = [bytearray(length) for _ in range((net.size+2)//3)]
    for w in sinks:
        w[first:last+1] = b"\x07"*(last+1-first)
    ready = list(veto.eligibility(net.initial()))
    for t in ready:
        w = bytearray(length)
        w[t-3:t+2] = b"\x07"*5
        waves.append(w)
    waves.extend(sinks)
    events = [[] for _ in ready]

    def active(line, t):
        return any((waves[d.chip][t-d.delay] >> d.pin) & 1 for d in line)

    for t in range(min(ready), last+1):
        for j, (x, y) in enumerate(wires[r:r+l]):
            if t < ready[j] or len(events[j]) > n or active(y, t) or not active(x, t):
                continue
            events[j].append(t)
            ready[j] = t+STRIDE
            width = 1 if len(events[j]) > n else 5
            waves[r+j][t+4:t+4+width] = b"\x07"*width
    require(all(len(s) == n+1 and s[-1] <= fall(n, 0)-4 for s in events), "No drain")
    replies = tuple(binary(active(wires[k][0], PULSE+STEP*t+5) for t in range(n))
                    for k in range(r))
    stops = [FIRST+8*(n+1)-3]*r+[e[-1]+4 for e in events]+[last]*len(sinks)
    return waves, events, stops, replies


def trial(runner, name, net, *, lag=0, skew=0, back=0, wrong=None):
    ports, hosts = program(net)
    wires, nets = layout(net, lag, skew, back)
    length = max(h.end for h in hosts)
    waves, events, stops, replies = expected(net, wires, length)
    r, l = len(net.observe), len(net.links)
    states, fired = net.history()
    hits = tuple(count(net.n, t) for t in stops[r:r+l])
    for h, e in zip(hits, events, strict=True):
        require(e[h:] == [clear(net.n)+STRIDE*j for j in range(net.n+1-h)], "Bad clear")
    want = net.replies(states)
    correct = tuple(sum(s) for s in zip(*fired))
    if wrong is None:
        require(hits == correct and want == replies, "Mispredicted activity")
        for i, e in enumerate(events):
            require(e[:hits[i]] == [PULSE+8*j for j, row in enumerate(fired) if row[i]],
                    "Bad live transition")
    else:
        require(wrong == (hits, replies) and wrong != (correct, want), "Missing fault")

    traces, logs, result = bank.execute(runner, name, ports, wires, hosts, length, joined=True)
    for i, (tr, log, wave, stop) in enumerate(zip(traces, logs, waves, stops, strict=True)):
        inspect(log)
        require(all(q.valid and q.code == Code.ACCEPTED for q in log), "Transaction failure")
        require(tr.column(16, before=True) == wave, f"Unexpected drive on chip {i}")
        require(tr.stops() == [stop], f"Unexpected fall on chip {i}")
        if i >= r:
            bank.receipt(log, TAG)
        else:
            reply = export(log, net.n+1)
            require(reply == binary(b & 1 for b in tr.column(19)[FIRST+1:FIRST+1+8*(net.n+1):8]),
                    "Return capture")
            require(binary(c == "0" for c in reply[1:]) == replies[i], "Wrong answer")
    result.update(size=net.size, steps=net.n, links=net.links, groups=net.controls, taps=net.observe,
                  seed=sorted(net.seed), lag=lag, skew=skew, back=back, nets=nets, stops=stops,
                  tx=r, clamps=len(ports)-r-l, activity=hits, expected=correct,
                  live=replies, predicted=want, wall=length+max(result["boot"]),
                  commands=sum(1+len(im.words)+len(q) for im, q in zip(ports, logs, strict=True)))
    return result

def paths(runner):
    diamond = relations.flip_path()
    extinction = relations.Board(2, ((0, 1, 0), (1, 0, 0)), frozenset({0}),
                                 (("1"*64, "1"*23+"0"+"1"*40),), (None, 0))
    return [
        trial(runner, "paths-split", diamond),
        trial(runner, "paths-margin", diamond, lag=4, skew=6, back=1),
        trial(runner, "paths-stop", extinction, lag=4, skew=6, back=1),
        trial(runner, "paths-dark", relations.Board(1, ((0, 0, 0),), frozenset(), (("1",),), (None,))),
        trial(runner, "paths-live", relations.Board(1, ((0, 0, 0),), frozenset({0}), (("1",),), (None,))),
    ]


def path_controls(runner):
    diamond = relations.flip_path()
    return [
        trial(runner, "paths-expire", diamond, lag=5, skew=6, back=1,
              wrong=((0, 0, 1, 0, 0), ("100000000", "0"*9, "0"*9, "100000000"))),
        trial(runner, "paths-permit", diamond, skew=7,
              wrong=((3,)*5, ("1"*9, "001"*3, "100"*3, "010"*3))),
        trial(runner, "paths-rx", diamond, back=2,
              wrong=((3, 3, 3, 2, 3), ("0"*9,)*4)),
    ]
