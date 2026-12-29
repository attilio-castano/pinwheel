"""Two independent encoders on X, guard and result reader on G.

The four chips share a clock. Each has a separate precomputed
quad script. No host waits for a data-dependent event.
"""
from streaming_transport import Opcode, bits_left
from streaming_wire_cases import require
from .clocked import Port, boot
from .line import read
from .programs import binary, bits
from .slots import Schedule, together
from .wires import Network, open_drain


LAUNCH = 585


def resolve(time, pads):
    a, b, c, d = pads
    g = open_drain((c, d), 1)
    x = open_drain((a, b), 1)
    return g, g, x | (g << 1), g


def schedule(ports, tag, left, right, n, budget, slot, release):
    """Grant two 32-bit words after the previous two have entered the engine."""
    length = len(left)
    require(length == len(right) and length > 0 and n > 0 and length % n == 0, "Symbol count")
    period = slot * (length//n)
    plans = [Schedule(p) for p in ports]
    for i, plan in enumerate(plans):
        plan.add(493 if i == 3 else 0, Opcode.START, expected_generation=1,
                 bit_count=(length, length, budget, n)[i])
    for plan, word in zip(plans[:2], (left, right), strict=True):
        for offset in range(0, len(word), 64):
            t = 245 if not offset else 405+slot*offset
            plan.add(t, Opcode.EXCHANGE64, tag=tag, tx_offset=offset,
                     data=bits_left(bits(word[offset:offset+64])))
    for i in range(0, n, 32):
        t = max(plans[3].end, LAUNCH + period*min(i+32, n) - 60)
        plans[3].add(t, Opcode.EXCHANGE0, tag=tag, rx_ack=i)
    plans[3].add(plans[3].end, Opcode.EXCHANGE0, tag=tag, rx_ack=n)
    for plan in plans:
        plan.add(max(plan.end, LAUNCH+release), Opcode.RELEASE, tag=tag)
    return plans


def play(net, plans, tag, length, predicted):
    """Check the complete digital wires from launch, then all host readouts."""
    wires, hits, samples, ends = predicted
    start = min(net.edges)
    stop = len(net.completions)

    def check(t, replies):
        if t >= LAUNCH:
            g, x = wires[min(t-LAUNCH, len(wires)-1)]
            pair = [r["edge_inputs"] for r in replies]
            require(pair == [g, g, x | (g << 1), g], f"Tick {t-LAUNCH}, inputs {pair} vs G={g} X={x}")
        else:
            require(replies[3]["edge_inputs"] == 1, "Premature launch")

    logs = together(net, plans, observe=check)
    done = {i: t-start-LAUNCH for t, i in net.completions[stop:]}
    require(len(net.completions) == stop+4 and done == dict(enumerate(ends)),
            f"Unexpected halts {done} vs {ends}")
    for log in logs:
        require(all(r.tag == tag and not r.fault for r in log), "Wrong transfer")
        require(log[0].busy and not log[-1].busy and not log[-1].retained, "Failed release")
    for log in logs[:2]:
        for i, r in enumerate(log[1:-1]):
            require(r.tx_accepted == min(length, 64*(i+1)), "TX credit")
    answer = binary(read(logs[-1], len(samples)))
    require(answer == binary(wires[t][0] for t in samples), "Wrong sample times")
    return dict(rx=answer, tag=tag, hits=hits, samples=samples, done=done, ticks=min(net.edges)-start,
                packets=[[f"{r.packet:052x}" for r in log] for log in logs])


def repeat(runner, label, images, cases, visit, **fields):
    with runner(label, 4, scripted=True) as (chips, _, report):
        ports = [Port(boot(c, im)) for c, im in zip(chips, images, strict=True)]
        network = Network(chips, resolve)
        rows = [visit(network, ports, 65537+i, *case, **fields) for i, case in enumerate(cases)]
        report.update(cases=rows, programs=[im.words for im in images],
                      commands=[p.sequence for p in ports], **fields)
    return report
