"""Two duplex sources and two cross-connected accumulators.

Slow edges are odd fast ticks. X is the intersection of the two
transmitters. Both receivers see U. C sees X,V and E sees X,U.
All host scripts are fixed before the first edge.
"""
from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_transport import MAX_BITS, Opcode, bits_left
from streaming_wire_cases import require
from . import feedback as fb
from .clocked import Port, boot
from .lanes import TAG, inspect
from .programs import HALT, binary, bits
from .slots import Schedule, independent
from .wires import Network, open_drain

START = 338   # fast TX data. Slow test t sees pre-edge 339 + 2*t.
PERIODS = (1, 1, 2, 2)


def programs():
    tx = lower([Instruction("stream", Cell(low_cycles=3, high_cycles=4, transmit=True,
                receive=True, tx_enable_mode=True, low_enabled=1)), HALT], idle_enabled=1)
    start = Instruction("drive_wait", pins=Pins(), guard=Guard(1, 1))
    c = lower([start, Instruction("stream", Cell(low_cycles=3, high_cycles=1,
               high_enabled=1), Guard(3, 0)), HALT])
    e = lower([start, Instruction("stream", Cell(low_cycles=1, high_cycles=8,
               high_enabled=1), Guard(3, 2)), HALT], idle_enabled=1)
    return tx, tx, c, e


def resolver(delay):
    """Optional one slow tick of extra delay on either feedback input."""
    prior = (1, 1)

    def resolve(t, pads):
        nonlocal prior
        x = open_drain(pads[:2], 1)
        u, v = (open_drain([z], 1) for z in pads[2:])
        links = prior[0] if delay == "u" else u, prior[1] if delay == "v" else v
        if t % 2:
            prior = u, v
        return u, u, x | (links[1] << 1), x | (links[0] << 1)
    return resolve


def predict(left, right, budgets, delay, phase):
    """Model launch, hits, pulses and final fetch without the phase machine."""
    n = len(left)
    end = 4*n
    limit = 7*n + 160
    x = bytearray(limit)
    for j, (a, b) in enumerate(zip(bits(left), bits(right), strict=True)):
        if a and b:
            for k in range(4-phase):
                x[4*j+k] = 1

    u, v = bytearray(limit), bytearray(limit)
    u[:8] = bytes([1])*8
    v[:6] = bytes([1])*6
    c, e = 6, 4
    first, second = [], []
    for t in range(limit-14):
        if x[t]:
            continue
        if t >= c and not v[t-(delay == "v")] and len(first) < budgets[0]:
            first.append(t)
            c = t+6
            # On its final fetch C stays released at idle.
            length = 4 if len(first) < budgets[0] else limit-t-4
            u[t+4:t+4+length] = bytes([1])*length
        if t >= e and u[t-(delay == "u")] and len(second) < budgets[1]:
            second.append(t)
            e = t+11
            # E releases for one fetch tick, then sinks at idle.
            length = 2 if len(second) < budgets[1] else 1
            v[t+11:t+11+length] = bytes([1])*length
    require((len(first), len(second)) == budgets, "Guard failed to drain")
    require(first[-1] >= end and second[-1] >= end, "Premature final match")
    return (x, u, v), (first, second)


def quad(ports, left, right, budgets):
    a, b, c, e = data = [Schedule(p) for p in ports]
    n = len(left)
    for plan, count in zip(data, (n, n, *budgets), strict=True):
        plan.add(0, Opcode.START, expected_generation=1, bit_count=count)
    for plan, word in ((a, left), (b, right)):
        plan.add(245, Opcode.EXCHANGE64, tag=TAG, tx_offset=0, data=bits_left(bits(word[:64])))
        for i in range(0, n, 32):
            start = min(n, i+64)
            plan.add(517+8*i, Opcode.EXCHANGE32 if start < n else Opcode.EXCHANGE0,
                     tag=TAG, tx_offset=start, rx_ack=i,
                     data=bits_left(bits(word[start:start+32])) if start < n else 0)
        plan.add(plan.end, Opcode.EXCHANGE0, tag=TAG, tx_offset=n, rx_ack=n)
        plan.add(plan.end, Opcode.RELEASE, tag=TAG)
    for plan in (c, e):
        plan.add(250+7*n, Opcode.RELEASE, tag=TAG)
    return data


def export(replies, n):
    require(replies[1].tx_accepted == min(n, 64) and not replies[1].rx_valid, "First offer")
    output = []
    for j, r in enumerate(replies[2:-2]):
        require(r.rx_start == len(output) == 32*j and r.rx_valid == min(32, n-32*j),
                "Dropped RX chunk")
        require(r.tx_accepted == min(n, 96+32*j), "Lost TX credit")
        output.extend(r.rx_bits)
    ack = replies[-2]
    require(ack.retained and ack.rx_start == len(output) == n and not ack.rx_valid, "Lost RX ack")
    return binary(output)


def trial(runner, label, ops, select, *, delay=None, phase=1, wrong=None):
    require(delay in (None, "u", "v") and phase in (0, 1), "Unsupported control")
    left, right = fb.offer(ops), fb.choose(select)
    n = len(left)
    require(0 < len(ops) and n == len(right) <= MAX_BITS, "Unsupported stream length")
    budgets = tuple((4*n+p-1)//p+1 for p in (6, 11))
    (x, u, v), events = predict(left, right, budgets, delay, phase)
    origin = START+phase
    ends = [START+8*n-1]*2 + [origin+2*(events[0][-1]+4), origin+2*(events[1][-1]+11)]

    def observe(chip, tick, reply):
        if chip < 2:
            if tick >= START:
                require(reply["edge_inputs"] == u[min((tick-START+1-phase)//2, len(u)-1)],
                        f"Reader {chip} tick {tick}")
            return
        t = tick-START//2
        if t < 0:
            if tick >= 95:
                require(not reply["edge_inputs"] & 1, "Premature X")
            return
        i = min(t, len(x)-1)
        other = v[max(0, i-(delay == "v"))] if chip == 2 else u[max(0, i-(delay == "u"))]
        require(reply["edge_inputs"] == x[i] | (other << 1), f"Guard {chip} tick {t}")

    with runner("feedback-"+label, 4, scripted=True) as (chips, _, report):
        images = programs()
        ports = [Port(boot(c, im)) for c, im in zip(chips, images, strict=True)]
        net = Network(chips, resolver(delay), periods=PERIODS, phases=(0, 0, phase, phase))
        scripts = quad(ports, left, right, budgets)
        replies, ticks = independent(net, scripts, observe)
        require(sorted(net.completions) == sorted((t, j) for j, t in enumerate(ends)), "Unexpected halt")
        packets = list(map(inspect, replies))
        a, b = (export(log, n) for log in replies[:2])
        require(a == b == binary(u[:4*n:4]), "Samples do not match predicted U")
        target = list(fb.trace(ops, select))
        if phase:
            states = fb.decode(a)
            require(states == (target if wrong is None else wrong), "Unexpected state")
            require((states != target) == (wrong is not None), "Control did not change state")
        else:
            require(a[-4:] == "0000" and "0000" not in fb.SIGNATURES, "Undetected wrong phase")
            states = None
        report.update(programs=[im.words for im in images], ticks=ticks, packets=packets,
                      events=events, stops=ends, budgets=budgets, delay=delay, phase=phase,
                      tx=[left, right], rx=a, target=target, states=states, ops=ops, select=select)
    return report


def feedback(runner):
    swap = (1, 0, 2, 3, 4)
    collapse = (0, 1, 2, 3, 3)
    ops = [fb.ROTATE, swap, fb.ROTATE, fb.ROTATE, swap, fb.ROTATE, fb.ROTATE, collapse]
    select = [True]*len(ops)
    return [trial(runner, "swap", ops, select),
            trial(runner, "conditional", ops, [True, False]*4)]


def feedback_controls(runner):
    args = ([(0,)*5], [True])
    return [trial(runner, "delay-u", *args, delay="u", wrong=[4]),
            trial(runner, "delay-v", *args, delay="v", wrong=[1]),
            trial(runner, "even", *args, phase=0)]


def feedback_full(runner):
    """All 5^5 operations in all five states. Explicit long-run suite."""
    cases, seen = [], set()
    for j, ops in enumerate(fb.batches()):
        case = trial(runner, f"all-{j}", ops, [True]*len(ops))
        seen.update(zip([0]+case["states"][:-1], ops, strict=True))
        cases.append(case)
    require(len(seen) == 5**6, "Incomplete state/operation coverage")
    return cases
