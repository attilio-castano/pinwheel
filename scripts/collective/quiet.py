"""A simultaneous START lowering of the six-job example.

The host sends counts, never a job number, crew number or answer.
Requests are private START operands. Each column and the duty question
are separate images. All taps can independently cost 0..2 clocks.
"""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, WaitLimit, lower
from streaming_wire_cases import require

from . import bank
from .cadence_pins import ACCEPT
from .dial import DEFAULT, Program
from .flow import natural
from .flow_date_emit import pulse
from .flow_date_install import price
from .lanes import TAG
from .programs import HALT


# Pre-edge clocks since the beginning of START framing. Acceptance is 90.
FIRST = 256
SLOT = 36
STEP = 9
VOTE = FIRST + SLOT
CHOOSE = VOTE + 5
SAMPLE = CHOOSE + 5
# Last wake-up, latest tap, slowest responder, pulse width, final wire.
CLOSE = CHOOSE + 7*SLOT + 2 + (5+2*STEP) + 4 + 2

# Ports 0..5 for A, 6..11 for B. Then shared services.
CLOCK, GAP, ROM, CREW, QUESTION, RX = 12, 13, 14, 17, 20, 21


def high(mask, delay, width):
    """One pulse row. Idle through the boundary, active only in HIGH."""
    return Instruction("pulse", Cell(low_cycles=delay-1, high_cycles=width, high_enabled=mask))


def wait(t, guard, cell=Cell()):
    """First raw sample at t. The two-stage sampler is part of the schedule."""
    return pulse(0, t-ACCEPT-cell.low_cycles-1), Instruction("stream", cell, guard)


def request(i, program=DEFAULT):
    # Zero skips the stream. One gives a single guarded match.
    # This puts the skipped pulse nine ticks before a grant.
    advance = program.timing(i)
    at = FIRST + SLOT*(i % 6) - advance
    body = wait(at, Guard(1, 1, WaitLimit.misses(8)), Cell(low_cycles=6))
    mask = 3 if i == 4 or 6 <= i < 11 else 1
    grant = high(mask, SLOT-2-5+advance, 7)
    # A's job 2 blocks job 4. Its first pulse only uses the grant wire.
    copy = [high(2, SLOT-7-1, 7)] if i == 2 else []
    return lower([*body, grant, *copy, HALT])


def clock():
    # One high phase of one clock every SLOT ticks. After seven such
    # strobes, send a final wake-up on the selected-job bus.
    strobe = Cell(low_cycles=SLOT-2, high_enabled=1)
    align = VOTE-ACCEPT-strobe.low_cycles-3
    return lower([pulse(0, align), Instruction("stream", strobe), high(2, SLOT+3, 4), HALT])


def vacancy():
    # Input 0 high means no grant. Input 1 low is the strobe.
    body = wait(VOTE, Guard(3, 1, WaitLimit.misses(6*SLOT+3)))
    # Send the selected job on one wire. Give crew 3 a fixed fallback
    # on the race wire, three steps after the earliest ordinary reply.
    return lower([*body, pulse(1, 4), high(2, 5+3*STEP-4, 4), HALT])


def column(values):
    """Seven private eligibility bits. The trailing return to LOW is
    outside the selected pulse. Two entries fit into each pulse row.
    """
    require(len(values) == 7 and all(v in (0, 1) for v in values), "Need seven bits")
    # Pull low to veto. HALT releases all vetoes for the last wake-up.
    values = tuple(1-v for v in values)
    start = CHOOSE-2
    head = Cell(low_cycles=start-ACCEPT-3, high_cycles=SLOT-1, high_enabled=values[0])
    body = [Instruction("pulse", Cell(low_cycles=SLOT-1, high_cycles=SLOT-1,
                                      low_enabled=values[j], high_enabled=values[j+1]))
            for j in (1, 3, 5)]
    return lower([Instruction("stream", head), *body, HALT])


def responder(i):
    # The extra HIGH time delays the reply relative to the arriving
    # request. The last possible wake-up uses the 255th guard test.
    body = wait(CHOOSE, Guard(3, 2, WaitLimit.misses(255)), Cell(high_cycles=1+STEP*i))
    return lower([*body, pulse(1, 4), HALT])


def question(mask):
    """Every nonconstant pattern on four points is a circular interval
    or alternating. Halve the period in the latter case.
    """
    require(natural(mask) and mask < 16, "Expected a four-bit mask")
    zeros = [1-(mask >> i & 1) for i in range(4)]
    if zeros[:2] == zeros[2:]:
        zeros = zeros[:2]
    period = STEP*len(zeros)
    span = sum(zeros)*STEP
    if span in (0, period):
        cell = Cell(low_cycles=period-2, high_enabled=zeros[0], low_enabled=zeros[0])
        align = SAMPLE-2-period-ACCEPT-2
    else:
        first = next(i for i, z in enumerate(zeros) if z and not zeros[i-1])
        cell = Cell(low_cycles=period-span-1, high_cycles=span, high_enabled=1)
        align = SAMPLE-2-period+first*STEP-ACCEPT-cell.low_cycles-3
    return lower([pulse(0, align), Instruction("stream", cell), HALT]), 1+7*SLOT//period


def reader():
    body = wait(SAMPLE, Guard(1, 0, WaitLimit.misses(250)), Cell(receive=True, rx_input=1))
    return lower([*body, HALT])


def late_blocker(src, pad, dst):
    """A single extra tick between B's job 1 and job 2."""
    return 2 + int((src, pad, dst) == (7, 1, 8))


def wiring(lag):
    """Each sink sees a separately delayed copy of every contributor.
    The same output pad can be tapped by many inputs on the same net.
    """
    def wire(to, *sources):
        return tuple(bank.Tap(i, pin, lag if natural(lag) else lag(i, pin, to))
                     for i, pin in sources)

    result = [((), ()) for _ in range(RX+1)]
    for i in (4, 5):
        result[i] = (wire(i, (2, 1), (4, 1)), ())
    for i in range(7, 12):
        result[i] = (wire(i, *((j, 1) for j in range(6, 11))), ())
    result[GAP] = (wire(GAP, *((j, 0) for j in range(12))), wire(GAP, (CLOCK, 0)))
    for i in range(3):
        result[CREW+i] = (wire(CREW+i, (GAP, 0), (CLOCK, 1)), wire(CREW+i, (ROM+i, 0)))
    replies = [(CREW+i, 0) for i in range(3)]
    result[RX] = (wire(RX, *replies, (GAP, 1)), wire(RX, (QUESTION, 0)))
    return tuple(result)


@dataclass(frozen=True)
class Network:
    images: tuple
    plans: tuple
    wires: tuple
    periods: tuple
    length: int

    def budget(self):
        nets = {tuple((tap.chip, tap.pin) for tap in line) for p in self.wires for line in p if line}
        rounds = len(self.plans[RX].frames)//4
        last = self.length - self.length//rounds + CLOSE
        cost = price(self.images, self.plans, self.periods, 1, self.length, last, 0, len(nets))
        return dict(cost, rx_bits=rounds)


def install(a, b, mask, book, *, lag=2, program=DEFAULT):
    return series(((a, b),), mask, book, lag=lag, program=program)


def series(pairs, mask, book, *, lag=2, program=DEFAULT):
    """Upload once. Each pair starts a new transfer after the last release."""
    require(1 <= len(pairs) <= 64, "Expected a short sequence")
    require(isinstance(program, Program), "Expected local timing choices")
    require(book.crews == 3 and len(book.eligible) == 7, "Need a 7 by 3 directory")
    table, repeat = question(mask)
    images = (*(request(i, program) for i in range(12)), clock(), vacancy(),
              *(column(tuple(row >> i & 1 for row in book.eligible)) for i in range(3)),
              *(responder(i) for i in range(3)), table, reader())
    plans = bank.plans(images)
    start = 0
    for r, (a, b) in enumerate(pairs):
        require(all(natural(i) and i < 64 for i in (a, b)), "Need two six-bit requests")
        counts = [x >> j & 1 for x in (a, b) for j in range(6)]
        bank.launch(plans, counts+[7, 1]+[1]*6+[repeat, 1], start)
        for i, p in enumerate(plans):
            bank.close(p, TAG+r, start+CLOSE, int(i == RX))
        start = plans[RX].end
    return Network(images, tuple(plans), wiring(lag), (1,)*len(images), plans[RX].end)
