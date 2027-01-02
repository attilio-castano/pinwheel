"""A simultaneous START lowering of the six-job example.

The host sends counts, never a job number, crew number or answer.
Requests are private START operands. Each column and the duty question
are separate images. All taps can independently cost 0..2 clocks.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from . import bank
from .checks import natural
from .contacts import Every, Hold, Script, place, pulse, sinks
from .dial import DEFAULT, Program
from .slots import ACCEPT, TAG, price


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


def request(i, program=DEFAULT):
    # Zero skips the stream. One gives a single guarded match.
    # This puts the skipped pulse nine ticks before a grant.
    advance = program.timing(i)
    at = FIRST + SLOT*(i % 6) - advance
    free = Every(9, at=7, until="1", within=8)
    mask = 3 if i == 4 or 6 <= i < 11 else 1
    grant = pulse(SLOT-2-5+advance, 7, sinks(mask))
    # A's job 2 blocks job 4. Its first pulse only uses the grant wire.
    copy = [pulse(SLOT-7-1, 7, "-0")] if i == 2 else []
    return Script(*place(at-ACCEPT, free), grant, *copy)


def clock():
    # One high phase of one clock every SLOT ticks. After seven such
    # strobes, send a final wake-up on the selected-job bus.
    strobe = Every(SLOT, at=SLOT-2, drive=("", "0"))
    return Script(*place(VOTE-ACCEPT-3, strobe), pulse(SLOT+3, 4, "-0"))


def vacancy():
    # Input 0 high means no grant. Input 1 low is the strobe.
    free = Every(4, at=2, until="10", within=6*SLOT+3)
    # Send the selected job on one wire. Give crew 3 a fixed fallback
    # on the race wire, three steps after the earliest ordinary reply.
    return Script(*place(VOTE-ACCEPT, free), Hold(4, "0"), pulse(5+3*STEP-4, 4, "-0"))


def column(values):
    """Seven private eligibility bits. The trailing return to LOW is
    outside the selected pulse. Two entries fit into each pulse row.
    """
    require(len(values) == 7 and all(v in (0, 1) for v in values), "Need seven bits")
    # Pull low to veto. HALT releases all vetoes for the last wake-up.
    veto = tuple(sinks(1-v) for v in values)
    at = CHOOSE-2-ACCEPT-3
    head = Every(at+SLOT, at=at, drive=("", veto[0]))
    body = [Hold(2*SLOT, veto[j], change=(SLOT, veto[j+1])) for j in (1, 3, 5)]
    return Script(head, *body)


def responder(i):
    # The extra HIGH time delays the reply relative to the arriving
    # request. The last possible wake-up uses the 255th guard test.
    chosen = Every(4+STEP*i, at=2, until="01", within=255)
    return Script(*place(CHOOSE-ACCEPT, chosen), Hold(4, "0"))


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
        bit = sinks(zeros[0])
        answer = Every(period, at=period-2, drive=(bit, bit))
        align = SAMPLE-2-period-ACCEPT-2
    else:
        first = next(i for i, z in enumerate(zeros) if z and not zeros[i-1])
        answer = Every(period, at=period-span-1, drive=("", "0"))
        align = SAMPLE-2-period+first*STEP-ACCEPT-answer.at-3
    return Script(Hold(align), answer), 1+7*SLOT//period


def reader():
    chosen = Every(4, at=2, until="0", within=250, sample=1)
    return Script(*place(SAMPLE-ACCEPT, chosen))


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
        rounds = len(self.plans[RX].frames)//4
        last = self.length - self.length//rounds + CLOSE
        return price(self, release=last, rx=rounds)


def install(a, b, mask, book, *, lag=2, program=DEFAULT):
    return series(((a, b),), mask, book, lag=lag, program=program)


def scripts(mask, book, program=DEFAULT):
    """Twenty-two local programs. The two request masks are still unknown."""
    require(isinstance(program, Program), "Expected local timing choices")
    require(book.crews == 3 and len(book.eligible) == 7, "Need a 7 by 3 directory")
    table, repeat = question(mask)
    return (*(request(i, program) for i in range(12)), clock(), vacancy(),
            *(column(tuple(row >> i & 1 for row in book.eligible)) for i in range(3)),
            *(responder(i) for i in range(3)), table, reader()), repeat


def series(pairs, mask, book, *, lag=2, program=DEFAULT):
    """Upload once. Each pair starts a new transfer after the last release."""
    require(1 <= len(pairs) <= 64, "Expected a short sequence")
    source, repeat = scripts(mask, book, program)
    images = tuple(s.compile() for s in source)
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
