"""Six local START bits select one of 64 answers on a single pulled-up wire.

    parity = Table.of(lambda x: x.bit_count() % 2)
    job = parity.install(0b101100)

Only the image at port 5 depends on the predicate. Only bit i of the
address enters port i. Each image, even the reader, has exactly one stream.
"""
from dataclasses import dataclass, replace
from functools import lru_cache

from streaming_wire_cases import require

from . import bank
from .checks import natural
from .contacts import Every, Hold, Script, Wait, place, pulse, sinks
from .slots import ACCEPT, TAG, price


RX = 6
# Receiver of the pulse or data from source i.
LISTENER = (1, 2, 3, 5, RX, RX)


@dataclass(frozen=True)
class Timing:
    """One table word lasts 'pitch' clocks, including a final return to the first level."""
    pitch: int
    first: int
    marker: int
    begin: int
    close: int

    def pos(self, k):
        return self.pitch*(k//2) + self.first*(k % 2)

    @property
    def listen(self):
        return self.begin + self.pos(47) + 10 - self.marker


# Times in pre-edge script ticks. START is accepted at 90.
TIMINGS = {q.pitch: q for q in (Timing(27, 13, 672, 904, 2416),
                               Timing(28, 14, 672, 904, 2480),
                               Timing(29, 14, 680, 920, 2544))}
CLOSE = TIMINGS[28].close


def offset(i, timing):
    """A count of one shifts by the weight of bit i. Zero skips."""
    ticks = timing.pos(1 << i)
    return Every(ticks, at=ticks//2-1)


def hear():
    return Wait("0", within=255)


def event(i, timing):
    dates = (256, 280, 336, 448, timing.marker)
    if i in (0, 4):
        prefix = [Hold(dates[4]-dates[0])] if i == 4 else []
        delay = dates[0]-ACCEPT-3
    else:
        prefix = place(dates[i-1]-ACCEPT, hear())
        delay = dates[i]-dates[i-1]-5
    return Script(*prefix, offset(i, timing), pulse(delay, 4))


def reader(timing):
    # Arm at the earliest marker, then sample relative to its actual arrival.
    before = (timing.marker-ACCEPT)//2
    early = timing.listen//2-2
    return Script(Hold(before), Hold(before), hear(),
                  Hold(early), Hold(timing.listen-4-early), Every(4, at=2, sample=0))


def wiring(lag):
    """All six drivers on input 0 of every chip. Input 1 stays high."""
    def line(j):
        return tuple(bank.Tap(i, 0, lag if natural(lag) else lag(i, j)) for i in range(6))
    require(natural(lag) or callable(lag), "Use a delay or tap function")
    return tuple((line(j), ()) for j in range(7))


def late(i, j):
    """The third marker tick with all other taps ideal. Exposes the two shorter timings."""
    return 3 if (i, j) == (4, RX) else 0


@dataclass(frozen=True)
class Network:
    images: tuple
    plans: tuple
    wires: tuple
    length: int
    release: int = CLOSE
    periods: tuple = (1,)*7

    def budget(self):
        return price(self, release=self.release)


@dataclass(frozen=True)
class Table:
    word: int
    pitch: int = 28

    def __post_init__(self):
        require(natural(self.word) and self.word < 1 << 64, "Expected 64 answers")
        require(natural(self.pitch) and self.pitch in TIMINGS, "Expected 27, 28 or 29 clocks per pair")

    @classmethod
    def of(cls, predicate, pitch=28):
        rows = tuple(predicate(x) for x in range(64))
        require(all(type(b) in (bool, int) and b in (0, 1) for b in rows), "Expected a bit per input")
        return cls(sum(b << x for x, b in enumerate(rows)), pitch)

    def __getitem__(self, x):
        require(natural(x) and x < 64, "Expected six local bits")
        return self.word >> x & 1

    def exposed(self, inputs=range(64)):
        """Inputs that can return a wrong answer for marker 0–3, other taps 0–2."""
        def slip(x):
            return {27: x ^ 1, 28: x | 1, 29: x}[self.pitch]
        return [x for x in inputs if self[x] != self[slip(x)]]

    def fastest(self, inputs=range(64)):
        """Select once for the whole domain, before installing any chip."""
        domain = tuple(inputs)
        candidates = (replace(self, pitch=w) for w in sorted(TIMINGS))
        return next(t for t in candidates if not t.exposed(domain))

    def scripts(self):
        # Bit 4 moves the marker later. Every other bit moves the table later.
        # Store the answers in that relative order. A zero sinks the wire.
        q = TIMINGS[self.pitch]
        low = [1-self[k ^ 47] for k in range(64)]
        cells = [Hold(q.pitch, sinks(low[k]), change=(q.first, sinks(low[k+1])))
                 for k in range(0, 64, 2)]
        table = Script(*place(448-ACCEPT, hear()), offset(5, q), Hold(q.begin-453), *cells)
        return (*(event(i, q) for i in range(5)), table, reader(q))

    @lru_cache(64)
    def images(self):
        return tuple(s.compile() for s in self.scripts())

    def install(self, x, *, lag=2):
        require(natural(x) and x < 64, "Expected six local bits")
        images = self.images()
        plans = bank.plans(images)
        counts = [x >> i & 1 for i in range(6)] + [1]
        bank.launch(plans, counts, 0)
        close = TIMINGS[self.pitch].close
        for i, plan in enumerate(plans):
            bank.close(plan, TAG, close, int(i == RX))
        return Network(images, tuple(plans), wiring(lag), plans[RX].end, close)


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
