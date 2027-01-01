"""Synthesize public TX streams, one guard, and a fixed host schedule per port."""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard
from streaming_transport import MAX_BITS, Opcode, decode_request
from streaming_wire_cases import require

from . import bank
from .arbitration_pins import OPEN, stream, tx
from .arbitration_raw import send
from .bank import Tap
from .cadence_pins import ACCEPT
from .feedback_pins import START
from .final_pins import match
from .lanes import TAG
from .switch_raw import Profile, simulate
from .switches import Switch, Tape, rotation

FIRST = 350    # First raw test, in observer clocks from the end of cold boot.


@dataclass(frozen=True)
class Offer:
    who: str
    line: str
    piece: str
    clock: int     # fast clocks, counting from the end of upload
    mode: int      # 0 veto, 2 or 4 gate source for that test spacing
    idle: int

    @property
    def image(self):
        if self.mode == 2:
            return tx(2, 1, 0, 2)
        if self.mode == 4:
            return tx(2, 1, 3)
        return tx(idle=self.idle)

    @property
    def stop(self):
        return self.clock+4*len(self.piece)-1

    def check(self, i, trace):
        if self.mode:
            word = send(self.piece, 2, 1, clock=True, mask_low=self.mode == 4)
            if self.mode == 2:
                # No pad is enabled on the boundary or the waiting LOW.
                word = bytearray(word)
                word[3::4] = bytes(len(self.piece))
        else:
            word = send(self.piece, 1, 2)
        require(self.clock >= START and trace.stops() == [self.stop],
                f"Port {i} stops {trace.stops()} vs {self.stop}")
        tail = trace.length-self.stop-1
        match(i, "enables", trace.column(16, True)[self.clock:], word+bytes([self.idle])*tail)


def sources(tape, width, split):
    require(1 <= split <= MAX_BITS, "TX segment size")
    scale = 4//width
    origin = scale*(FIRST+1)-1
    end = origin+4*((tape.depth+1)*(tape.n+1))
    for name, line, pos, word in tape.offers():
        if name == "gate":
            # Keep the gate closed for at least three observer ticks before phase zero.
            word = "0"*scale+word
            start = origin-4*scale-(2 if width == 4 else 0)
            require(width == 2 or len(word) <= split, "W=4 clock holds low while waiting")
            mode = width
        else:
            start = origin+4*pos-1
            mode = 0
        for j in range(0, len(word), split):
            piece = word[j:j+split]
            drain = name == ("force" if tape.depth else "fill") and j+len(piece) == len(word)
            yield Offer(name, line, piece, start+4*j, mode, int(drain))
    if width == 4:
        # Close the final two intermediate ticks after the gate TX halts.
        yield Offer("tail", "B", "0", end-3, 0, 0)


def run(runner, name, tape, width=4, *, delay=0, skew=0, wrong=False, split=MAX_BITS,
        late=False):
    """Delay is in guard ticks. Skew adds fast ticks to ordinary veto sources only."""
    p = Profile(width, tape.n+1)
    raw = simulate(tape, width, delay, wrong=wrong, late=late)
    items = tuple(sources(tape, width, split))
    scale = 4//width
    images = [u.image for u in items]
    images.append(stream(Cell(low_cycles=p.low, high_cycles=p.high, low_enabled=1), Guard(3, 2)))
    if width == 2 and p.k == 257:
        require(tuple(images[-1].words) == (0x402c00000047fff9, 2), "Byte observer")
    guard = len(items)
    periods = (1,)*guard+(scale,)
    lines = dict(Y=[Tap(guard, 0, delay*scale)], B=[])
    for i, src in enumerate(items):
        lag = skew if not src.mode and src.who != "tail" else 0
        lines[src.line].append(Tap(i, 0, lag))
        if src.mode:
            lines[src.line].append(Tap(i, 1))
    wires = [OPEN]*guard+[(tuple(lines["Y"]), tuple(lines["B"]))]
    plans = bank.plans(images)
    bank.launch(plans[:-1], [len(u.piece) for u in items], 0)
    bank.launch(plans[-1:], [tape.depth+2], FIRST-p.low-4-ACCEPT+int(late))
    for plan, u in zip(plans[:-1], items, strict=True):
        bank.supply(plan, TAG, 0, u.piece, 4, skew=u.clock-START)
    release = FIRST+len(raw.inputs)
    for plan, period in zip(plans, periods, strict=True):
        bank.close(plan, TAG, release*scale//period)
    end = max(plan.end*period for plan, period in zip(plans, periods, strict=True))
    length = (end+scale-1)//scale*scale
    traces, replies, report = bank.execute(runner, "switch-"+name, images, wires, plans,
                                           length, joined=True, periods=periods)
    for i, (tr, log) in enumerate(zip(traces, replies, strict=True)):
        require(not any(r.fault for r in log), f"Fault on {i}")
        bank.receipt(log, TAG, tx=len(items[i].piece) if i < guard else 0)
        if i < guard:
            items[i].check(i, tr)
    tr = traces[-1]
    require(tr.stops() == [FIRST+raw.stop], f"Guard stop {tr.stops()} vs {FIRST+raw.stop}")
    stop, = tr.stops()
    actual = p.read(stop, FIRST+p.period*(tape.depth+1))
    require((tape.answer != actual) == wrong, "Timestamp discrepancy")
    match(guard, "feedback", tr.column(16, True)[FIRST:release], raw.enable)
    lead = 3-int(late)
    require(all(v < 2 for v in tr.column(19)[FIRST-lead:FIRST]), "B open before start")
    require(tr.column(16, True)[FIRST-1] == int(late), "Initial LOW clearance")
    pins = tr.column(19)[FIRST:release]
    # Intermediate closed ticks may legitimately see the tails of vetoes.
    mask = lambda data: bytes(v if v & 2 else 0 for v in data)
    match(guard, "tests", mask(pins), mask(raw.inputs))
    report.update(k=p.k, periods=periods, width=width, origin=FIRST, skew=skew, delay=delay, late=late,
                  path=tuple(tape.path()), expected=tape.answer, answer=actual, split=split,
                  names=[(u.who, u.line) for u in items], edits=[s.support for s, _ in tape.steps],
                  sweeps=tape.depth, tx_bits=sum(len(u.piece) for u in items), rx_bits=0,
                  stops=[u.stop for u in items]+[stop], release=release, nets=2,
                  wall=736*scale+length, commands=sum(3+len(h.frames) for h in plans),
                  service=735*len(plans)+sum(n for h in plans for _, _, n in h.frames),
                  frames=[[(t, req.packet) for t, req, _ in h.frames] for h in plans])
    return report


def paired(a, b, changes):
    for key in ("periods", "programs", "boot", "commands", "service", "names",
                "tx_bits", "wall", "release", "packets"):
        require(a[key] == b[key], f"Changed {key}")
    edits = {}
    for i, (u, v) in enumerate(zip(a["frames"], b["frames"], strict=True)):
        for (t, x), (s, y) in zip(u, v, strict=True):
            require(t == s, "Input-dependent service")
            if x != y:
                left, right = decode_request(x), decode_request(y)
                diff = left.logical ^ right.logical
                require(left.opcode == Opcode.EXCHANGE64 and 0 < diff < 2**64, "Control field")
                name = a["names"][i][0]
                edits[name] = edits.get(name, 0)+diff.bit_count()
    require(edits == changes, f"Wrong voter edits {edits}")


def switch_small(runner):
    programs = ((4, 2, 3, 1), (1, 1, 1, 1))
    reports = []
    for i, table in enumerate(programs):
        s = Switch.make(table)
        for x in (1, 2, 4):
            pair = [run(runner, f"small-{i}-{x}-{v}", Tape(x, ((s, (bool(v),)),)))
                    for v in (0, 1)]
            paired(*pair, {"vote-0-0": s.support})
            require(pair[0]["answer"][1] == pair[1]["answer"][1], "Choice changes charge")
            reports.extend(pair)
    return reports


def switch_controls(runner):
    s = Switch.make((1, 1, 3))
    tape = Tape(2, ((s, (True,)),))
    seq = [run(runner, f"hold-{d}-{j}", tape, delay=d, skew=j)
           for d in range(2) for j in range(2)]
    for report in seq[1:]:
        paired(seq[0], report, {})
    residual = run(runner, "residual", tape, delay=1, late=True, wrong=True)
    require(residual["answer"] == (0, 0) and residual["stops"][-1] == 402,
            "Expected initial LOW at phase zero")
    seq.append(residual)
    pair = [run(runner, f"fast-{d}", tape, width=2, delay=d, wrong=bool(d))
            for d in range(2)]
    paired(*pair, {})
    require([p["answer"] for p in pair] == [(1, 1), (3, 0)], "Expected silent feedback loss")
    seq.extend(pair)
    op = Switch.make(rotation(9, 1))
    # Exercise both the gate and veto streams on either side of multiple seams.
    tapes = [Tape(x, ((op, (False, True)),)) for x in (1, 9)]
    pair = [run(runner, f"split-{j}", job, 2, split=47) for j, job in enumerate(tapes)]
    paired(*pair, {"fill": 2})
    return seq+pair


def switch_teams(runner):
    # Add 3, 2, 6, 4 modulo seven, each conditioned on either of two voters.
    def series(bit):
        groups = ((False, True), (True, True), (bit, False), (False, False))
        calls = tuple((Switch.make(rotation(7, by)), group)
                      for by, group in zip((3, 2, 6, 4), groups, strict=True))
        return Tape(6, calls)
    a, b = (run(runner, f"sum-{i}", series(bool(i)), skew=1, delay=1) for i in (0, 1))
    paired(a, b, {"vote-2-0": 7})
    require((a["answer"][0], b["answer"][0]) == (4, 3), "Team sum")
    return [a, b]


def switch_byte(runner):
    s = Switch.make(rotation(256, 1))
    require(len(s.word) == 257, "Unexpected rotation packing")
    pair = [run(runner, f"byte-{v}", Tape(256, ((s, (bool(v),)),)), 2) for v in (0, 1)]
    paired(*pair, {"vote-0-0": 256})
    require([r["answer"] for r in pair] == [(256, 1), (1, 1)], "Wraparound")
    return pair
