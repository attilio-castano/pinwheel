"""Change programs on seven connected devices. No reset, rewiring or host branching."""
from collections import Counter
from dataclasses import dataclass

from streaming_ready_compile import validate_image
from streaming_transport import Opcode
from streaming_wire_cases import require

from . import bank, echo, fold, parallel
from .checks import natural
from .seven import Election, PEERS
from .slots import ACCEPT, nets


@dataclass(frozen=True)
class Board:
    a: int = 7
    b_first: int = 96

    def __post_init__(self):
        require(all(natural(m) and m < 128 for m in (self.a, self.b_first))
                and self.a.bit_count() == 3, "Choose three A drivers and seven pin orders")

    def first(self, i, j):
        """Does output zero of device i reach input zero of device j?"""
        return bool((self.a >> i ^ self.b_first >> j) & 1)

    def missing(self):
        return [(i, j) for i, j in enumerate(fold.LISTENER) if not self.first(i, j)]

    def wires(self):
        def lane(j, front):
            return tuple(bank.Tap(i, 0, fold.late(i, j)) for i in PEERS if self.first(i, j) == front)
        return tuple((lane(j, True), lane(j, False)) for j in PEERS)


def layouts():
    """Every labeled A bank of three and every choice of the seven tap orders."""
    for a in range(128):
        if a.bit_count() == 3:
            for m in range(128):
                yield Board(a, m)


def rule(x):
    return (x & 7) != 0 and (x & 56) != 0


TABLE = fold.Table.of(rule)
BALLOT = echo.resident(low=5)


def examples(x):
    require(natural(x) and x < 64, "Choose six bits")
    yield TABLE
    yield TABLE.fastest()
    yield Election(x, low=5, probe=False)
    yield Election(x, 0, "0000001", 5, False)
    yield Election(0, 0, "1", 5, False)
    yield Election(127, 0, "0", 5, False)


@dataclass(frozen=True)
class Phase:
    program: fold.Table | Election
    tag: int
    launch: int
    end: int

    @property
    def frames(self):
        return slice(self.launch, self.end)


@dataclass(frozen=True)
class Session:
    x: int
    images: tuple
    wires: tuple
    plans: tuple
    phases: tuple[Phase, ...]
    periods: tuple = (1,)*7

    @property
    def length(self):
        return self.phases[-1].end

    def budget(self):
        commands = Counter(Opcode.WRITE for im in self.images for _ in im.words)
        commands[Opcode.COMMIT] = len(self.images)
        service = 245*commands.total()
        for p in self.plans:
            for _, req, size in p.frames:
                commands[req.opcode] += 1
                service += size
        wall = self.length+max(bank.cold_size(im.words) for im in self.images)
        return dict(devices=len(self.plans), nets=len(nets(self.wires)), words=commands[Opcode.WRITE], commands=commands.total(),
                    frames={k.name: n for k, n in commands.items()}, service=service, wall=wall,
                    edges=wall*len(self.plans), tx_bits=0, rx_bits=2)


def upload(plans, images, tick):
    """All seven COMMITs finish together. Pay for the longest image."""
    depth = max(len(im.words) for im in images)
    for p, image in zip(plans, images, strict=True):
        validate_image(image)
        require(not image.idle_levels and not image.idle_enabled, "Expected released idle")
        start = tick+245*(depth-len(image.words))
        for i, w in enumerate(image.words):
            p.add(start, Opcode.WRITE, address=i, word=w)
            start = p.end
        p.add(start, Opcode.COMMIT, count=len(image.words))
    return plans[0].end


def install(x=8, *, board=Board()):
    """Install the table, repair it in place, then replace it with a resident vote."""
    require(board.a == 7, "The rule fixes the bank membership")
    images = TABLE.images()
    plans = tuple(bank.plans(images))
    phases = []
    tick, generation = 0, 1
    action = bytearray()
    for n, op in enumerate(examples(x), 1):
        lookup = isinstance(op, fold.Table)
        if n in (2, 3):
            tick = upload(plans, op.images() if lookup else (BALLOT,)*7, tick)
            generation += 1
        counts = ([x >> i & 1 for i in range(6)]+[1] if lookup else
                  [1 if op.vote(i) else 2 for i in PEERS])
        tag = generation << 16 | n
        for i, p in enumerate(plans):
            p.add(tick, Opcode.START, expected_generation=generation, bit_count=counts[i])
            if lookup:
                deadline = tick+fold.TIMINGS[op.pitch].close
                if i == 5:
                    # Read the table owner's status in parallel with RX.
                    # A missed trigger can look like a perfectly good one.
                    p.add(deadline, Opcode.EXCHANGE0, tag=tag)
                bank.close(p, tag, deadline, int(i == fold.RX))
            else:
                p.add(p.end, Opcode.EXCHANGE0, tag=tag)
                p.add(p.end, Opcode.EXCHANGE0, tag=tag)
                p.add(p.end, Opcode.RELEASE, tag=tag)
        end = max(p.end for p in plans)
        phases.append(Phase(op, tag, tick, end))
        if not lookup and op.fault is not None:
            action.extend(op.act(t-ACCEPT) for t in range(end-tick))
        tick = end
    job = Session(x, images, board.wires(), plans, tuple(phases))
    return parallel.Run(job, 0, bytes(action), phases[3].launch)
