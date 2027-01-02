"""Six local START bits select one of 64 answers on a single pulled-up wire.

    parity = Table.of(lambda x: x.bit_count() % 2)
    job = parity.install(0b101100)

Only the image at port 5 depends on the predicate. Only bit i of the
address enters port i. Each image, even the reader, has exactly one stream.
"""
from dataclasses import dataclass
from functools import lru_cache

from streaming_ready_compile import Cell, Guard, Instruction, Pins, WaitLimit, lower
from streaming_wire_cases import require

from . import bank
from .flow import natural
from .flow_date_emit import pulse
from .flow_date_install import price
from .lanes import TAG
from .programs import HALT
from .quiet import high


# Pre-edge script ticks. One four-clock pulse per event.
DATES = (256, 280, 336, 448, 672, 904)
PITCH = 14
READ = 900
CLOSE = 2480
RX = 6
# Receiver of the pulse or data from source i.
LISTENER = (1, 2, 3, 5, RX, RX)


def offset(i):
    """Zero skips, one takes exactly 2**i more cell widths."""
    half = (PITCH << i)//2
    return Instruction("stream", Cell(low_cycles=half-1, high_cycles=half))


def hear():
    return Instruction("drive_wait", pins=Pins(), guard=Guard(1, 0, WaitLimit.misses(255)))


def listen(t):
    """Search for the first low from t. START accepted at 90."""
    return pulse(0, t-90), hear()


def event(i):
    if i in (0, 4):
        prefix = [pulse(0, DATES[4]-DATES[0])] if i == 4 else []
        delay = DATES[0]-93
    else:
        prefix = listen(DATES[i-1])
        delay = DATES[i]-DATES[i-1]-5
    return lower([*prefix, offset(i), high(1, delay, 4), HALT])


def reader():
    # Arm at 672. Wait for the marker, then sample 900 ticks later.
    take = Instruction("stream", Cell(low_cycles=2, receive=True))
    return lower([pulse(0, 291), pulse(0, 291), hear(),
                  pulse(0, 448), pulse(0, 448), take, HALT])


def wiring(lag):
    """All six drivers on input 0 of every chip. Input 1 stays high."""
    def line(j):
        return tuple(bank.Tap(i, 0, lag if natural(lag) else lag(i, j)) for i in range(6))
    require(natural(lag) or callable(lag), "Use a delay or tap function")
    return tuple((line(j), ()) for j in range(7))


def late(i, j):
    """One tick past the latest allowed marker at the reader. Every other tap is ideal."""
    return 3 if (i, j) == (4, RX) else 0


@dataclass(frozen=True)
class Network:
    images: tuple
    plans: tuple
    wires: tuple
    length: int
    periods: tuple = (1,)*7

    def budget(self):
        return price(self.images, self.plans, self.periods, 1, self.length, CLOSE, 0, 1)


@dataclass(frozen=True)
class Table:
    word: int

    def __post_init__(self):
        require(natural(self.word) and self.word < 1 << 64, "Expected 64 answers")

    @classmethod
    def of(cls, predicate):
        rows = tuple(predicate(x) for x in range(64))
        require(all(type(b) in (bool, int) and b in (0, 1) for b in rows), "Expected a bit per input")
        return cls(sum(b << x for x, b in enumerate(rows)))

    def __getitem__(self, x):
        require(natural(x) and x < 64, "Expected six local bits")
        return self.word >> x & 1

    @lru_cache(64)
    def images(self):
        # Bit 4 moves the marker later. Every other bit moves the table later.
        # Store the answers in that relative order. A zero sinks the wire.
        low = [1-self[k ^ 47] for k in range(64)]
        cells = [Instruction("pulse", Cell(low_cycles=PITCH-1, high_cycles=PITCH-1,
                                           low_enabled=low[k], high_enabled=low[k+1]))
                 for k in range(0, 64, 2)]
        table = lower([*listen(DATES[3]), offset(5), pulse(0, DATES[5]-DATES[3]-5), *cells, HALT])
        return (*(event(i) for i in range(5)), table, reader())

    def install(self, x, *, lag=2):
        require(natural(x) and x < 64, "Expected six local bits")
        images = self.images()
        plans = bank.plans(images)
        counts = [x >> i & 1 for i in range(6)] + [1]
        bank.launch(plans, counts, 0)
        for i, plan in enumerate(plans):
            bank.close(plan, TAG, CLOSE, int(i == RX))
        return Network(images, tuple(plans), wiring(lag), plans[RX].end)


def read(traces, job):
    """Only inspect post-decision port replies. No predicate, address or timing oracle."""
    bit = None
    for i, (trace, plan) in enumerate(zip(traces, job.plans, strict=True)):
        log = trace.responses(plan)
        require(not any(r.fault for r in log), f"Fault at port {i}")
        bits = bank.receipt(log, TAG, rx=int(i == RX))
        if i == RX:
            bit = int(bits)
    require(bit in (0, 1), "Missing RX bit")
    return bit
