"""Reach the minimum 246-clock receive interval and probe the first stall."""
from pad_io import PadDrive
from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_transport import Opcode
from streaming_wire_cases import require

from .clocked import Port, boot, receive, transaction
from .programs import HALT, binary
from .sni import WIRE_BITS, expected_pins
from .wires import IDLE


def short(req):
    require(req.opcode == Opcode.EXCHANGE0, "Only a single RX beat")
    # Previous end supplies the leading deselect. One RX-only beat
    # completes CRC a tick earlier than the two-beat TX case.
    t = transaction(req)
    return t[1:142] + t[143:]


def rx_image():
    return lower([Instruction("drive_wait", pins=Pins(), guard=Guard(2, 2)),
                  Instruction("stream", Cell(low_cycles=1, high_cycles=3, receive=True)), HALT])


def single(runner, n):
    require(n in (128, 129), "Choose a capacity control")
    bits = tuple(j in (31, 63, 95, 127, 128) for j in range(WIRE_BITS))
    with runner(f"one-{n}", 1, scripted=True) as (chips, _, report):
        chip = chips[0]
        image = rx_image()
        port = Port(boot(chip, image))
        tick, complete = -245, []
        replies, out = [], []

        def drive(pins):
            nonlocal tick
            v = expected_pins(bits, tick-1)
            before = chip.snapshot.busy
            s = chip.tick(**pins, drive=PadDrive(levels=v, enabled=3))
            require(s["edge_inputs"] == v and not s["enabled"], "Wrong incoming pads")
            if before and not s["busy"]:
                complete.append(tick)
            tick += 1
            return s

        def request(op, **fields):
            req = port.issue(op, **fields)
            wave = short(req) if op == Opcode.EXCHANGE0 else transaction(req)
            start = tick
            r = receive(req, [drive(x) for x in wave])
            require(r.tag == 65537, "Different owner")
            replies.append(dict(start=start, op=op.name, packet=f"{r.packet:052x}"))
            return r

        start = request(Opcode.START, expected_generation=1, bit_count=n)
        require(start.busy and tick == 0, "First frame")
        while tick < 94:
            drive(IDLE)
        for i in range((n+31)//32):
            r = request(Opcode.EXCHANGE0, tag=65537, rx_ack=len(out))
            require(r.rx_start == len(out) and r.rx_valid == min(32,n-32*i), f"Bad RX {r}")
            out.extend(r.rx_bits)
        ack = request(Opcode.EXCHANGE0, tag=65537, rx_ack=n)
        require(ack.rx_start == n and ack.retained and not ack.rx_valid, "Missing ACK")
        released = request(Opcode.RELEASE, tag=65537)
        require(not released.busy and not released.retained, "Owner not released")
        require(out[:128] == list(bits[:128]), "Earlier failure")
        require(complete == [666 if n == 128 else 682], "Wrong RX completion")
        require(n == 128 or not out[128], "Missing silent bit loss")
        report.update(words=image.words, n=n, completed=complete,
                      replies=replies, rx=binary(out), expected=binary(bits[:n]))
    return report


def single_limit(runner):
    return [single(runner, n) for n in (128, 129)]
