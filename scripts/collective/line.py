"""One data wire, four clocks per raw bit, two listeners.

The falling edge of a single leading pulse starts both receivers.
All three programs remain constant as payload and length change.
"""
from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_transport import MAX_BITS, Opcode, bits_left
from streaming_wire_cases import require

from .clocked import Port, boot
from .lanes import TAG, inspect
from .programs import HALT, binary
from .slots import Schedule, together
from .wires import Network


def images():
    mark = Instruction("pulse", Cell(low_cycles=256, high_cycles=4, low_enabled=1,
                                     high_enabled=1, high_levels=1))
    send = Instruction("stream", Cell(low_cycles=1, high_cycles=2, low_enabled=1, high_enabled=1,
                                      transmit=True))
    tx = lower([mark, send, HALT], idle_enabled=1)
    wait = [Instruction("drive_wait", pins=Pins(), guard=Guard(1, v)) for v in (1, 0)]
    rx = [lower([*wait, Instruction("stream", Cell(low_cycles=1+4*i, high_cycles=6-4*i,
                receive=True)), HALT]) for i in (0, 1)]
    return (tx, *rx)


def tx_schedule(port, bits, delay=0):
    length = len(bits)
    plan = Schedule(port)
    plan.add(0, Opcode.START, expected_generation=1, bit_count=length)
    for offset in range(0, length, 64):
        plan.add(245 + 4*offset + (delay if offset else 0), Opcode.EXCHANGE64, tag=TAG,
                 tx_offset=offset, data=bits_left(bits[offset:offset+64]))
    plan.add(max(plan.end, 380+4*length), Opcode.RELEASE, tag=TAG)
    return plan


def rx_schedule(port, length):
    plan = Schedule(port)
    plan.add(0, Opcode.START, expected_generation=1, bit_count=length)
    for offset in range(0, length, 32):
        plan.add(538 + 8*offset, Opcode.EXCHANGE0, tag=TAG, rx_ack=offset)
    plan.add(plan.end, Opcode.EXCHANGE0, tag=TAG, rx_ack=length)
    plan.add(plan.end, Opcode.RELEASE, tag=TAG)
    return plan


def read(replies, count):
    output = []
    for r in replies[1:-2]:
        require(r.rx_start == len(output) and r.rx_valid == min(32,count-len(output)) and
                not r.tx_accepted, f"Lost RX at {r.rx_start}, count {r.rx_valid}")
        output.extend(r.rx_bits)
    ack = replies[-2]
    require(ack.retained and ack.rx_start == len(output) == count and not ack.rx_valid, "Failed ACK")
    return output


def drive(bits, tick, stall):
    if tick < 354:
        return int(348 <= tick < 352)
    offset = tick-354
    if offset >= 256:
        if offset < 256+stall:
            return 0
        offset -= stall
    k, phase = divmod(offset, 4)
    return int(k < len(bits) and phase < 3 and bits[k])


def run_line(runner, label, bits, delay=0):
    require(2 <= len(bits) <= MAX_BITS and 0 <= delay <= 19, "Unsupported length or delay")
    tx, a, b = images()
    stall = max(0, delay-17) if len(bits) > 64 else 0

    def wire(t, pads):
        require(pads[0].enabled == int(t > 90) and not pads[1].enabled and not pads[2].enabled, "Drive")
        bit = pads[0].levels & pads[0].enabled
        return 0, bit, bit

    def check(t, observations):
        expected = drive(bits, t, stall)
        require(observations[0]["levels"] == expected,
                f"TX waveform at {t}: {observations[0]['levels']} vs {expected}")

    with runner("line-"+label, 3, scripted=True) as (chips, _, report):
        ports = [Port(boot(c, p)) for c, p in zip(chips, (tx, a, b), strict=True)]
        sizes = (len(bits[::2]), len(bits[1::2]))
        plans = [tx_schedule(ports[0], bits, delay), rx_schedule(ports[1], sizes[0]),
                 rx_schedule(ports[2], sizes[1])]
        link = Network(chips, wire)
        replies = together(link, plans, observe=check)
        packets = list(map(inspect, replies))
        for i, r in enumerate(replies[0][1:-1]):
            require(r.tx_accepted == min(len(bits), 64*(i+1)), "TX credit")
        even, odd = [read(r, n) for r, n in zip(replies[1:], sizes, strict=True)]
        assembled = [None] * len(bits)
        assembled[::2] = even
        assembled[1::2] = odd
        expected = bits if stall < 2 else bits[:64] + (False,) * (len(bits)-64)
        require(tuple(assembled) == expected,
                f"First mismatch {next((i for i, (x, y) in enumerate(zip(assembled, expected)) if x != y), None)}")
        stops = [(354 + 4*len(bits) + stall, 0)]
        stops.extend((357 + 8*n, i) for i, n in enumerate(sizes, 1))
        require(sorted(stops) == link.completions, "A listener slipped or the TX stall changed")
        report.update(words=[p.words for p in (tx, a, b)], ticks=max(p.end for p in plans),
                      delay=delay, length=len(bits), halt=link.completions, packets=packets,
                      tx=binary(bits), rx=binary(assembled))
    return report


def fixture(n):
    # Include long level runs and transitions across both 32- and 64-bit boundaries.
    return tuple(i == 64 or ((37*i + i//31 + 17*(i//211)) % 487 < 230) for i in range(n))


def line(runner):
    return run_line(runner, "1025", fixture(1025))


def line_controls(runner):
    return [run_line(runner, "short", (False, True)),
            run_line(runner, "low", (False,)*63),
            run_line(runner, "high", (True,)*64),
            run_line(runner, "tail", fixture(65))] + [
                run_line(runner, f"delay{d}", fixture(130), d) for d in (17, 18, 19)]


def line_max(runner):
    return run_line(runner, "max", fixture(MAX_BITS))
