"""Give each requester a duplex port, two A guards and one B guard.

carry and pass release their pins in response to a hit. claim vetoes.
On its last hit claim gives a single tick, then releases permanently.
The requester samples claim seven clocks into each opportunity. No host
knows the other calendars, reacts to a result, or injects a strobe.
"""
from random import Random

from streaming_ready_compile import Cell
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from . import bank, guard_array, veto_pins
from .allocation import Market
from .booking_pins import script
from .feedback_pins import START
from .guard_array import Detector, stream
from .lanes import TAG
from .programs import binary

T = 352
STEP = 12
HALF = 6


def slots(p, reserve=None):
    # A public upper bound lets us vary a quota by changing only its START.
    if reserve is None:
        reserve = sum(p.caps)
    require(type(reserve) is int and reserve >= sum(p.caps), "Insufficient drain reserve")
    return 2*p.n+reserve+p.depth


def enter(i):
    return T+STEP*i


def stages(p):
    for i, c in enumerate(p.caps):
        for phase, credit, opens in ((0, p.n+1, True), (0, c+1, False), (HALF, p.n+1, True)):
            yield Detector(enter(i)+phase-STEP, credit, low=4, match=3, opens=opens)


def strobes(p):
    """Start of the initial ten low ticks. The B wire is common to all stages."""
    return (T-10,)*((p.depth+2)//3)+(T+HALF-10,)


def streams(p):
    for g in p.grants:
        yield T-HALF, g+"1", None
    for i, w in enumerate(p.wants):
        yield enter(i)-HALF, w+"1", enter(i)-5


def program(p, reserve=None):
    periods = slots(p, reserve)
    require(periods <= MAX_BITS, "Strobe count exceeds START")
    tx = tuple(streams(p))
    guards = tuple(stages(p))
    clocks = strobes(p)
    ports = [stream(Cell(low_cycles=4, high_cycles=7, transmit=True, tx_enable_mode=True,
                         receive=sample is not None)) for _, _, sample in tx]
    ports.extend(g.port() for g in guards)
    ports.extend(stream(Cell(low_cycles=9, high_cycles=2, low_enabled=7)) for _ in clocks)
    hosts = bank.plans(ports)
    for h, (first, payload, sample) in zip(hosts[:len(tx)], tx, strict=True):
        bank.launch([h], [len(payload)], 0)
        script(h, payload, STEP, sample is not None, overlap=True)
        h.frames = [(t+first-START, req, n) for t, req, n in h.frames]
    after = len(tx)+len(guards)
    last = clocks[-1]+STEP*periods
    for h, g in zip(hosts[len(tx):after], guards, strict=True):
        bank.launch([h], [g.cells], g.f-90)
        bank.close(h, TAG, last+8)
    for h, start in zip(hosts[after:], clocks, strict=True):
        bank.launch([h], [periods], start-92)
        bank.close(h, TAG, last+8)
    return ports, hosts


def layout(p, kind):
    """One fixed delay per directed tap. Only exact copies may share a driver."""
    senders = len(p.grants)
    first = senders+p.depth
    clocks = first+3*p.depth
    end = clocks+len(strobes(p))-1
    require(kind in ("early", "late", "edge", "beyond") or type(kind) is int, "Unknown skew")
    rng = Random(kind)

    def tap(role, stage, chip, pin=0):
        if type(kind) is int:
            lag = rng.randrange(2)
        elif kind in ("edge", "beyond"):
            lag = int(role in ("A", "carry", "claim", "award", "live"))
            if kind == "beyond" and role == "award" and stage == 0:
                lag = 2
        else:
            lag = int(kind == "late")
        return bank.Tap(chip, pin, lag)

    def a(i):
        prev = ((tap("live", i, first+3*i-1),) if i else
                tuple(tap("grant", i, j) for j in range(senders)))
        return (tap("A", i, clocks+i//3, i % 3),)+prev

    wires = [((), ())]*senders
    wires.extend(((tap("award", i, first+3*i+1, 1),), ()) for i in range(p.depth))
    for i in range(p.depth):
        wires.append((a(i), ()))
        wires.append((a(i), (tap("want", i, senders+i),)))
        pins = (tap("carry", i, first+3*i), tap("claim", i, first+3*i+1))
        wires.append((pins, (tap("B", i, end),)))
    wires.extend([((), ())]*len(strobes(p)))
    return wires, veto_pins.disconnected(wires)


def samples(p):
    return tuple(s for _, _, s in streams(p))


def predicted(p, wires, length, reserve=None):
    periods = slots(p, reserve)
    sources, clocks, stops, done = [], [], [], []
    for start, word, _ in streams(p):
        w = bytearray(length)
        for j, ch in enumerate(word):
            t = start+STEP*j
            if ch == "0":
                w[t:t+STEP-1] = bytes([1])*(STEP-1)
        sources.append(w)
        stops.append(start+STEP*len(word)-1)
    for t in strobes(p):
        w = bytearray(length)
        last = t+STEP*periods
        w[t:last+1] = (bytes([7])*10+bytes(2))*periods+bytes([7])
        clocks.append(w)
        done.append(last)
    waves, events, ends, live = guard_array.predict(
        wires, length, sources, tuple(stages(p)), clocks, samples(p), STEP, p.n+1, done[-1])
    return waves, events, stops+ends+done, live

def timestamp(stop, origin):
    j, lag = divmod(stop-origin-4, STEP)
    require(j >= 0 and lag <= 1, "Outside completion aperture")
    return j


def read(n, c, i, reply, claim):
    """Local public observations. Ignore the launch sample in the duplex reply."""
    require(len(reply) == n+1 and set(reply) <= {"0", "1"}, "Bad allocation reply")
    rows = tuple(j for j, bit in enumerate(reply[1:]) if bit == "1")
    require(len(rows) <= c, "Too many awards")
    terminal = timestamp(claim, enter(i))
    if terminal < n:
        require(len(rows) == c and (not rows or rows[-1] < terminal), "Inconsistent denial")
        return rows, terminal, None
    require(terminal-n >= c-len(rows), "Insufficient dummy slots")
    return rows, None, terminal-n


def quantity(n, depth, total, last):
    """Global supply via the last forwarding guard, with no access to any offers."""
    j = timestamp(last, enter(depth-1)+HALF)
    h = 2*n+total-j
    require(0 <= h <= n, "Impossible supply")
    return h


def validate(p, events, stops, replies, *, beyond=False):
    senders = len(p.grants)
    first = senders+p.depth
    awards, spills, supply = p.scan()
    require(p.stable(awards), "Unstable oracle")
    jitter = []
    got, unpaid = [], 0
    total = 0
    for i, row in enumerate(p.pipeline()):
        a = enter(i)
        for g, indices in enumerate(row):
            start = a+(HALF if g == 2 else 0)
            lane = 3*i+g
            jitter.extend(t-start-STEP*j for t, j in zip(events[lane], indices, strict=True))
            require(timestamp(stops[first+lane], start) == indices[-1], "Wrong completion")
        # Lost supply and capacity both count as unavailable after passing the stage.
        require(row[0][-1] == 2*p.n-supply+total, "Carry conservation")
        total += p.caps[i]
        require(row[2][-1] == 2*p.n-supply+total, "Forward conservation")
        unpaid += p.caps[i]-len(awards[i])
        reply = replies[senders+i]
        stop = stops[first+3*i+1]
        if beyond and i == 0:
            require(reply[1:] == "1100", "Different delay fault")
            try:
                read(p.n, p.caps[i], i, reply, stop)
            except RuntimeError as exc:
                require(str(exc) == "Too many awards", "Different rejection")
            else:
                raise RuntimeError("Accepted a double award")
            continue
        answer = read(p.n, p.caps[i], i, reply, stop)
        require(answer == (awards[i], spills[i], unpaid if spills[i] is None else None),
                "Wrong award, first denial or cumulative deficit")
        got.append(answer[0])
    require(beyond or p.stable(got), "Unstable allocation")
    require(all(d in (0, 1) for d in jitter), "Contact escaped aperture")
    actual = quantity(p.n, p.depth, total, stops[first+3*p.depth-1])
    require(actual == supply, "Incorrect total")
    return jitter.count(0), jitter.count(1)


def trial(runner, name, p, kind, reserve=None):
    ports, hosts = program(p, reserve)
    wires, nets = layout(p, kind)
    length = max(h.end for h in hosts)
    waves, events, stops, live = predicted(p, wires, length, reserve)
    out = guard_array.check(runner, name, ports, wires, hosts, samples(p), STEP, p.n+1,
                            waves, stops, live, send_counts=[p.n+1]*len(live))
    bad = kind == "beyond"
    actual = out["live"]
    jitter = validate(p, events, out["stops"], actual, beyond=bad)
    boot = max(out["boot"])
    senders = len(p.grants)
    first = senders+p.depth
    ballots = [bits[1:] for bits in actual[senders:]]
    end = [boot+stops[first+3*i+1] for i in range(p.depth)]
    # RX item n contains the last award. Frames 0 and 1 are START and the initial TX.
    votes = [boot+t+size for h in hosts[senders:first] for t, _, size in [h.frames[2+p.n//32]]]
    lags = [d.delay for pair in wires for line in pair for d in line]
    service = sum(size for h in hosts for _, _, size in h.frames)+sum(t-1 for t in out["boot"])
    awards, spills, supply = p.scan()
    out.update(n=p.n, senders=senders, caps=p.caps, periods=slots(p, reserve),
               delay=kind, rejected=bad, nets=nets, paths=[lags.count(i) for i in range(3)],
               service=service, contacts=jitter, events=events, supply=supply, denied=spills,
               expected=awards, ballots=ballots, claim_times=end, exports=votes,
               final_supply=boot+stops[first+3*p.depth-1], tx_bits=first*(p.n+1),
               rx_bits=p.depth*(p.n+1))
    return out

def small():
    return Market(("1111",), ("1111", "1111", "1010"), (1, 1, 1))


def alloc_controls(runner):
    runs = [trial(runner, "alloc-"+kind, small(), kind)
            for kind in ("early", "late", "edge", "beyond")]
    good, bad = runs[-2:]
    require(bad["paths"][2] == 1 and good["events"] == bad["events"]
            and good["stops"] == bad["stops"] and good["ballots"][1:] == bad["ballots"][1:]
            and good["ballots"][0] == "1000", "Expected an isolated RX error")
    return runs


def cases():
    yield Market(("11",), ("11", "10"), (1, 1))  # stability costs one match
    yield Market(("101", "010"), ("111",)*3, (3, 3, 3))  # last possible clear
    yield Market(("1",), ("1",)*3, (0, 0, 1))
    yield Market(("1",), ("1",), (1,))
    yield Market(("0101110",), ("0000000", "0111100", "1111111"), (5, 2, 1))


def alloc_small(runner):
    return [trial(runner, f"alloc-case-{i}", p, 6133+i) for i, p in enumerate(cases())]


def chain(depth, first):
    require(depth >= 2 and first in (0, 1), "Expected neighboring requests")
    wants = tuple(binary(j in (i-1, i) for j in range(depth)) for i in range(depth))
    return Market(("1"*depth,), wants, (first,)+(1,)*(depth-1))


def alloc_chain(runner):
    d = 32
    runs = [trial(runner, "alloc-shift-"+str(x), chain(d, x), 9234, reserve=d) for x in range(2)]
    a, b = runs
    require(a["programs"] == b["programs"] and a["wall"] == b["wall"]
            and all(x != y for x, y in zip(a["ballots"], b["ballots"], strict=True)),
            "Expected every award stream to change with a single credit")
    return runs


def panel(first):
    n, owners, depth = 512, 32, 8
    rng = Random(4129)
    grants = tuple(("1" if first or i else "0")+binary(rng.randrange(27) != 0 for _ in range(n-1))
                   for i in range(owners))
    wants = tuple("1"+binary(rng.randrange(den) == 0 for _ in range(n-1))
                  for den in (2, 25, 3, 2, 5, 3, 2, 1))
    return Market(grants, wants, (16,)*depth)


def alloc_panel(runner):
    return [trial(runner, f"alloc-panel-{x}", panel(x), 21548) for x in range(2)]
