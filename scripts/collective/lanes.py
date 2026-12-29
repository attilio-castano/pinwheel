"""Stripe an unmodified five-clock transmitter across two RX engines.

The first high on TX_EN is the only alignment marker. Each listener
samples TXD every ten clocks. The three host scripts run in parallel.
"""
from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_transport import Opcode, bits_left
from streaming_wire_cases import require

from . import sni
from .clocked import Port, boot
from .programs import HALT, binary
from .slots import Schedule
from .wires import Network

START = -sni.PRELUDE
WORDS = 9
HALF = 32 * WORDS
TAG = sni.TAG


def receiver(lane):
    require(lane in (0, 1), "Choose an even or odd receiver")
    wait = Instruction("drive_wait", pins=Pins(), guard=Guard(2, 2))
    cell = Cell(low_cycles=1+5*lane, high_cycles=8-5*lane, receive=True)
    return lower([wait, Instruction("stream", cell), HALT])


def tx_script(port, bits):
    plan = Schedule(port)
    plan.add(START, Opcode.START, expected_generation=1, bit_count=len(bits))
    for i in range(WORDS):
        t = -248 if not i else 138 + (i-1)*320
        plan.add(t, Opcode.EXCHANGE64, tag=TAG, tx_offset=64*i, data=bits_left(bits[64*i:64*i+64]))
    plan.add(sni.STOP+1, Opcode.RELEASE, tag=TAG)
    return plan


def rx_script(port):
    plan = Schedule(port)
    plan.add(START, Opcode.START, expected_generation=1, bit_count=HALF)
    for i in range(WORDS):
        plan.add(320*(i+1), Opcode.EXCHANGE0, tag=TAG, rx_ack=32*i)
    plan.add(plan.end, Opcode.EXCHANGE0, tag=TAG, rx_ack=HALF)
    plan.add(plan.end, Opcode.RELEASE, tag=TAG)
    return plan


def inspect(replies):
    require(all(r.tag == TAG and not r.fault for r in replies), "Wrong transfer")
    require(replies[0].busy and not replies[-1].busy and not replies[-1].retained, "Owner leak")
    return [f"{r.packet:052x}" for r in replies]


def export(replies):
    result = []
    for i, r in enumerate(replies[1:-2]):
        require(r.rx_start == 32*i and r.rx_valid == 32 and not r.tx_accepted and not r.rx_queued,
                f"Lost export {i} at {r.rx_start} count={r.rx_valid} queued={r.rx_queued}")
        result.extend(r.rx_bits)
    ack = replies[-2]
    require(ack.retained and ack.rx_start == len(result) == HALF and not ack.rx_valid, "Wrong ACK")
    return result


def frame(runner, enable=0, data=0):
    require(0 <= enable <= 3 and 0 <= data <= 3, "Delay outside tested range")
    bits = sni.serial_bits(sni.fixture_frame())
    case = sni.Case("reference")
    programs = (sni.image(), receiver(0), receiver(1))
    history = [0] * (max(data, enable)+1)

    def resolve(t, pads):
        require(pads[0].enabled == (0 if t <= 90 else 3) and
                not pads[1].enabled and not pads[2].enabled, f"Wrong I/O at {t}: {pads}")
        history.append(pads[0].levels & pads[0].enabled)  # weak low before START
        pair = (history[-enable-1] & 2) | (history[-data-1] & 1)
        return case.raw(t+START), pair, pair

    with runner(f"stripe-{enable}-{data}", 3, scripted=True) as (chips, _, report):
        ports = [Port(boot(c, p)) for c, p in zip(chips, programs, strict=True)]
        plans = [tx_script(ports[0], bits), rx_script(ports[1]), rx_script(ports[2])]
        link = Network(chips, resolve)
        end = max(p.end for p in plans)
        edges = [link.step(parallel=[p.drive(t) for p in plans]) for t in range(START, end)]
        replies = [p.decode(START, log) for p, log in zip(plans, zip(*edges), strict=True)]
        packets = list(map(inspect, replies))
        for i, r in enumerate(replies[0][1:-1]):
            require(r.tx_accepted == 64*(i+1), "Wrong TX credit")
        left, right = map(export, replies[1:])
        decoded = tuple(x for pair in zip(left, right, strict=True) for x in pair)
        good = -2 <= enable-data <= 1
        expected = bits if good else (False,) * len(bits)
        require(decoded == expected and sni.phy_accepts(decoded) == good, "Wrong reassembled frame")
        phy = sni.check_wire(case, bits, [r[0] for r in edges[-START:]])
        completed = [(t+START, i) for t, i in link.completions]
        require(completed == [(2902, 0), (2906+enable, 1), (2906+enable, 2)], "Completion drift")
        report.update(words=[p.words for p in programs], active=end-START, packets=packets, completed=completed,
                      enable=enable, data=data, passed=good, sinks=[binary(left), binary(right)], phy=phy)
    return report


def striped(runner):
    return frame(runner)


def stripe_controls(runner):
    return [frame(runner, e, d) for e, d in ((0, 2), (1, 0), (0, 3), (2, 0))]
