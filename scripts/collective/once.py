"""Does the zero-length stream come before or after the wait?

One output loops back to input 0. No other chips, inputs or TX data.
Cold START and subsequent STARTs may see different initial pin values.
"""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, Pins, WaitLimit, lower
from streaming_transport import Opcode, command
from streaming_wire_cases import require

from . import bank, parallel
from .seven_pins import ACCEPT, TAG, decision, response


def program(later, park):
    wait = Instruction("drive_wait", pins=Pins(), guard=Guard(1, 0, WaitLimit.misses(1)))
    skip = Instruction("stream", Cell())
    rows = [skip, wait] if later else [wait, skip]
    return lower([*rows, Instruction("halt")], idle_enabled=int(park))


@dataclass(frozen=True)
class Trial:
    images: tuple
    wires: tuple
    plans: tuple
    length: int
    periods: tuple = (1,)


def install(later=False, park=True, lag=0):
    require(all(type(b) is bool for b in (later, park)) and type(lag) is int and lag in (0, 1),
            "Choose a valid order, idle drive and wire delay")
    images = (program(later, park),)
    plans = tuple(bank.plans(images))
    p, = plans
    for j in range(3):
        bank.launch(plans, (0,), p.end if j else 0)
        p.add(p.end, Opcode.EXCHANGE0, tag=TAG+j)
        p.add(p.end, Opcode.EXCHANGE0, tag=TAG+j)
        p.add(p.end, Opcode.RELEASE, tag=TAG+j)
    wires = (((bank.Tap(0, 0, lag),), ()),)
    return parallel.Run(Trial(images, wires, plans, p.end))


def inspect(run, traces):
    tr, = traces
    image, = run.job.images
    plan, = run.job.plans
    tap, = run.job.wires[0][0]
    wait = 0x0044000000000004
    later = int(image.words[0] == 1)
    require(image.words == ((1, wait, 2) if later else (wait, 1, 2)), "Changed program")
    stride = 986
    require(tr.length == stride*3 and not any(tr.column(15)), "Bad horizon or drive level")
    rows = []
    for j in range(3):
        offset = stride*j
        frames = plan.frames[4*j:4*j+4]
        start, request, size = frames[0]
        require(start == offset and size == 245 and request == command(
            request.sequence, Opcode.START, expected_generation=1, bit_count=0), "Changed START")
        yes = decision([response(tr, *frame) for frame in frames], TAG+j)
        t = offset+ACCEPT
        require(all(tr.column(k)[t:t+5] == bytes([v])*5 for k, v in [(5, 1), (6, 0), (7, 0)]),
                "Host service before the deadline")
        raw = tr.column(19)[t:t+6]
        require(yes == (raw[later] == 2), "Wrong guard result")
        done = 5 if yes else 3+later
        expected = bytearray(stride)
        expected[ACCEPT:ACCEPT+done-1] = b"\1"*(done-1)
        part = slice(offset, offset+stride)
        require(tr.column(14)[part] == expected, "Bad retention time")
        # From START until the wait begins, and again at rest, the
        # output uses the idle pads. At boot alone, the pins float.
        held = bytearray([image.idle_enabled])*stride
        if j == 0:
            held[:ACCEPT+1] = bytes(ACCEPT+1)
        held[ACCEPT+2+later:ACCEPT+done] = bytes(done-2-later)
        require(tr.column(16, True)[part] == held and tr.column(16)[part][-1] == image.idle_enabled,
                "Drive interval disagrees with the two rows")
        rows.append(dict(decisions=[yes], retained=done, raw=list(raw)))
    return dict(trace=parallel.identity(traces, (1,)), edges=tr.start+tr.length,
                words=[f"{w:016x}" for w in image.words], idle=image.idle_enabled,
                sample=later, lag=tap.delay, rounds=rows)


def examples():
    yield "wait-first", install(), ["0", "1", "1"]
    yield "skip-first", install(True), ["1", "1", "1"]
    yield "released", install(False, False), ["0", "0", "0"]
    yield "swap-released", install(True, False), ["0", "0", "0"]


def disturbances():
    yield "late", install(True, True, 1), ["0", "1", "1"]
