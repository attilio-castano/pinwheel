"""Route one stream per owner per tap using only strobe phase."""
from streaming_ready_compile import Cell
from streaming_wire_cases import require

from . import bank, guard_array, veto_pins
from .booking_pins import script
from .crossings import severed
from .feedback_pins import START
from .guard_array import Detector, stream
from .lanes import TAG
from .programs import binary
from .relation_rings import Rings
from .turnaround import Turn


def first(plan):
    return START+plan.period+6


def public(plan):
    u = plan.half
    return (0, u, -8, u-8)  # rotation A, B then direction AB, BA


def counts(plan):
    """Frontier before last read, first clamp, duration, last covered clock."""
    end = first(plan)+plan.period*plan.n
    hold = plan.n-plan.depth//2+1
    return end, end+2, hold, end+2+plan.period*hold


def detectors(plan):
    u, size = plan.half, plan.board.size
    # The first B receiver looks into the past. Its maximum delay
    # can reach a cold startup pulse when widening beyond five ticks.
    cold = max(2*u+2, 3*u-3)
    for hot in plan.board.initial()[:size]:
        yield Detector(first(plan)-(u-1 if hot else cold), plan.n-plan.depth//2+1, u-2, u)
    for _ in plan.board.links[size:]:
        yield Detector(first(plan)-max(2*u+3, cold), plan.n//2+1, u-3, 1)
    for _ in (0, 1):
        yield Detector(first(plan)-2*u-24, plan.n//2+1, match=3)
    for _ in range((len(plan.rings.taps())+2)//3):
        yield Detector(first(plan)-2*u-9, plan.n+1, opens=True)


def phases(plan):
    """Raw samples for symbol zero. Preserve the data interval on both phases."""
    sync = tuple(first(plan)+d-3 for d in public(plan))
    private = tuple(first(plan)+(1-plan.half if v is not None and v >= plan.rings.p else 1)
                    for v in plan.observe() for _ in range(plan.owners))
    return sync+private


def layout(plan, lag=0, skew=0, back=0):
    require(all(type(x) is int and 0 <= x <= plan.half-1 for x in (lag, skew, back)), "Probe range")
    tx = len(plan.transmit())
    bridge_end = tx+len(plan.board.links)
    clamp = tx+len(tuple(detectors(plan)))

    def clock(i):
        return (bank.Tap(i, 1), bank.Tap(i, 0))

    def permit(k):
        return (bank.Tap(bridge_end+2+k//3, k % 3),)+tuple(
            bank.Tap(4+k*plan.owners+i, 0, skew if i or plan.half == 4 else 0)
            for i in range(plan.owners))

    incoming = [[] for _ in range(plan.board.size)]
    for i, (_, v, _) in enumerate(plan.links(), tx):
        incoming[v].append(i)

    def line(v, delay):
        if v is None:
            return tuple(bank.Tap(i, 1, delay) for i in range(tx, bridge_end))
        return (bank.Tap(clamp+v//3, v % 3),)+tuple(bank.Tap(i, 0, delay) for i in incoming[v])

    wires = [(line(None, back), ()), (line(None, back), ()), ((), ()), ((), ())]
    if plan.half > 4:
        wires = [((), ())]*4
    wires.extend((line(v, back), ()) for v in plan.observe() for _ in range(plan.owners))
    for u, _, k in plan.links():
        wires.append((line(u, lag), clock(int(u >= plan.rings.p)) if k is None else permit(k)))
    wires.extend([(clock(2), ()), (clock(3), ())])
    markers = tuple(bank.Tap(i, 0) for i in (bridge_end, bridge_end+1))
    wires.extend([(markers, ())]*(clamp-bridge_end-2))
    wires.extend([((), ())]*((plan.board.size+2)//3))
    return wires, veto_pins.disconnected(wires)


def program(plan):
    control = Cell(low_cycles=plan.period-2, high_cycles=1, low_enabled=2,
                   transmit=True, receive=True, tx_enable_mode=True)
    ports = [stream(control)]*4
    for t in phases(plan)[4:]:
        lo = t-first(plan)+plan.half
        ports.append(stream(Cell(low_cycles=lo, high_cycles=plan.period-1-lo, transmit=True,
                                 receive=True, tx_enable_mode=True)))
    tx = len(ports)
    guards = tuple(detectors(plan))
    ports.extend(g.port() for g in guards)
    sink = stream(Cell(low_cycles=plan.period-2, high_cycles=1, low_enabled=7, high_enabled=7))
    ports.extend([sink]*((plan.board.size+2)//3))
    hosts = bank.plans(ports)
    bank.launch(hosts[:tx], [plan.n+1]*tx, 0)
    for i, (word, host) in enumerate(zip(plan.transmit(), hosts[:tx], strict=True)):
        shift = 8+public(plan)[i] if i < 4 else first(plan)-plan.half+3-START
        script(host, word, plan.period, True, overlap=True)
        host.frames = [(t+shift, req, n) for t, req, n in host.frames]
    _, start, count, last = counts(plan)
    for i, g in enumerate(guards, tx):
        bank.launch([hosts[i]], [g.cells], g.f-90)
        bank.close(hosts[i], TAG, last+8)
    for h in hosts[tx+len(guards):]:
        bank.launch([h], [count], start-92)
        bank.close(h, TAG, last+8)
    return ports, hosts


def predicted(plan, wires, length):
    """Resolve guard pulses from earlier pulses alone, including phantom hits."""
    _, clamp_at, _, last = counts(plan)
    words = plan.transmit()
    tx = len(words)
    starts = [first(plan)+d-plan.period+2 for d in public(plan)]
    starts += [first(plan)-plan.half+3]*(tx-4)
    waves = []
    for i, (start, word) in enumerate(zip(starts, words, strict=True)):
        w = bytearray(length)
        if i < 4:
            lo = start-START+92
            w[lo:start] = bytes([2])*(start-lo)
        for j, b in enumerate(word):
            t = start+plan.period*j
            bit = int(b == "0")
            if i < 4:
                w[t:t+plan.period] = bytes([bit+2]*(plan.period-2)+[bit, 2])
            else:
                w[t:t+plan.period-1] = bytes([bit])*(plan.period-1)
        waves.append(w)
    stops = [s+plan.period*(plan.n+1)-1 for s in starts]
    sinks = [bytearray(length) for _ in range((plan.board.size+2)//3)]
    for w in sinks:
        w[clamp_at:last+1] = bytes([7])*(last+1-clamp_at)
    waves, events, falls, replies = guard_array.predict(
        wires, length, waves, tuple(detectors(plan)), sinks, phases(plan), plan.period, plan.n+1, last)
    return waves, events, stops+falls+[last]*len(sinks), replies


def schedule(plan, fired):
    """Closed prediction from the half-step computation, without pin levels."""
    end = first(plan)+plan.period*plan.n
    for i, ((u, _, k), cell) in enumerate(zip(plan.links(), detectors(plan))):
        offset = plan.half if u >= plan.rings.p else 0
        data = [first(plan)+plan.period*j+offset for j, row in enumerate(fired) if i in row]
        require(len(data) < cell.cells, "Credit exhaustion")
        begin = end+(offset+2 if k is None else plan.half+2)
        yield data+[begin+cell.stride*j for j in range(cell.cells-len(data))]
    ab = [first(plan)+plan.period*j-8 for j in range(plan.n) if not j//plan.rings.height % 2]
    ba = [first(plan)+plan.period*j+plan.half-8 for j in range(plan.n) if j//plan.rings.height % 2]
    yield ab+[end-8]
    yield ba+[end+plan.half-6]
    for _ in range((len(plan.rings.taps())+2)//3):
        yield [u+4 for u in sorted(ab+ba)]+[end-4]


def observations(plan, replies):
    return tuple(plan.read(replies[i+4::plan.owners]) for i in range(plan.owners))


def expectation(plan, states):
    empty = "0"*(plan.n+1)
    public = ("0"+binary(b for _, b in states[:-1]), binary(a for a, _ in states), empty, empty)
    if plan.half > 4:
        public = (empty,)*4
    return public+tuple(w for w in plan.replies(states) for _ in range(plan.owners))


def trial(runner, name, rings, seed, stacks, *, wrong=None, half=4, **delays):
    plan = Turn.compile(rings, seed, stacks, half)
    wires, nets = layout(plan, **delays)
    ports, hosts = program(plan)
    length = max(h.end for h in hosts)
    states, fired = plan.history()
    reference = rings.product(seed, stacks)
    expected = list(schedule(plan, fired))
    want = expectation(plan, states)
    waves, events, stops, replies = predicted(plan, wires, length)
    expected_result = "1" in reference[-1]
    for result, rows in observations(plan, want):
        require(result == expected_result and all(x is None or x == y
                for x, y in zip(rows, reference, strict=True)), "Bad last writes")
    if wrong is None:
        require(expected == events and want == replies, "Timing changed the answer or activity")
    else:
        require(wrong == (events, replies) and wrong != (expected, want), "Unexpected control")
    samples = phases(plan)
    report = guard_array.check(runner, name, ports, wires, hosts, samples, plan.period, plan.n+1,
                               waves, stops, replies)
    report.update(shape=(rings.p,)+tuple(len(w) for w in reference),
                  lanes=len(rings.taps()), turns=rings.height, payload=rings.p*rings.q*plan.depth,
                  owners=plan.owners, seed=sorted(seed), steps=plan.n, delay=delays, nets=nets,
                  tx=len(samples), tx_bits=len(samples)*(plan.n+1), words=plan.transmit(),
                  expected=reference, observed=observations(plan, report['live']),
                  matches=events, taps=plan.observe(),
                  hits=tuple(sum(i in row for row in fired) for i in range(len(plan.board.links))),
                  decision=first(plan)+plan.period*plan.n+1+max(report["boot"]))
    if half != 4:
        report.update(half=half)
    return report


def turnaround(runner):
    return [
        trial(runner, "turn-live", Rings(1, 1, 1), {0}, (("1",)*4, ("1",)*4)),
        trial(runner, "turn-empty", Rings(1, 1, 1), set(), (("1",)*4, ("1",)*4)),
        trial(runner, "turn-handoff", Rings(2, 3, 6), {0}, (
            ("110100", "011110", "111100", "111101"),
            ("110101", "101111", "111011", "111111"),
            ("110110", "110101", "101100", "100111"))),
    ]


def turn_large(runner):
    r = Rings(15, 16, 60)
    a, b = (trial(runner, "turn-"+name, r, range(15), severed(r, 24, join=changed))
            for name, changed in (("cut", False), ("join", True)))
    require(all(a[k] == b[k] for k in ("wall", "decision", "commands", "nets", "programs",
                                      "seed", "taps", "tx_bits", "payload")), "Apparatus changed")
    require(sum(x != y for x, y in zip("".join(a["words"]), "".join(b["words"]), strict=True)) == 1,
            "Multiple changes")
    require(a["wall"] == 2791 and len(a["programs"]) == 308 and a["tx_bits"] == 12028
            and a["nets"] == 97 and a["payload"] == 5760, "Cost")
    for row, decision in ((a, False), (b, True)):
        require(row["observed"] == ((decision, row["expected"]),)*2, "Incomplete readout")
    return [a, b]


def turn_controls(runner):
    """Delay the state, the read, or the end of the private blank alone."""
    common = [[344, 360, 376], [356, 372, 382], [348, 360, 364, 376, 380]]
    args = Rings(1, 1, 1), {0}, (("1",)*4, ("1",)*4)
    return [
        trial(runner, "turn-late-state", *args, lag=1, wrong=(
            [[386, 394, 402], [390, 398, 406], [352, 390, 394], [390, 394, 398]]+common,
            ("01000", "10000", "00000", "00000", "10000", "10000"))),
        trial(runner, "turn-late-answer", *args, back=2, wrong=(
            [[386, 394, 402], [356, 372, 390], [352, 368, 390], [364, 380, 390]]+common,
            ("00101", "10000", "00000", "00000", "10000", "10000"))),
        trial(runner, "turn-late-blank", *args, skew=1, wrong=(
            [[386, 394, 402], [356, 372, 390], [352, 368, 391], [364, 380, 391]]+common,
            ("01111", "10101", "00000", "00000", "10101", "10101"))),
    ]


def turn_margin(runner):

    r = Rings(2, 3, 6)
    s = Rings(2, 3, 3)
    single = Rings(1, 1, 1), {0}
    full = (("1",)*4,)*2
    one = (full[0], tuple("1101"))
    yes = ("00000",)*4+("10101",)*2
    no = ("00000",)*4+("10000",)*2
    regular = [[426, 442, 458], [368, 400, 434], [360, 392, 434], [384, 416, 434]]
    timing = [[352, 384, 416], [376, 408, 426], [356, 380, 388, 412, 420]]
    lost = [[426, 442, 458], [434, 450, 466], [360, 434, 442], [434, 442, 450]]
    return [
        trial(runner, "turn-five", r, range(2), severed(r, 4), half=5, lag=1, skew=2, back=2),
        trial(runner, "turn-eight", r, range(2), severed(r, 4, join=True), half=8, lag=4, skew=5, back=5),
        trial(runner, "turn-middle", s, range(2), severed(s, 8), half=7, lag=3, skew=4, back=4),
        trial(runner, "turn-in", *single, one, half=8, lag=4, skew=5, back=5),
        trial(runner, "turn-state", *single, full, half=8, lag=5, skew=5, back=5, wrong=(lost+timing, no)),
        trial(runner, "turn-rx", *single, full, half=8, lag=4, skew=5, back=6, wrong=(regular+timing, no)),
        trial(runner, "turn-skew", *single, one, half=8, lag=4, skew=6, back=5, wrong=(regular+timing, yes)),
    ]
