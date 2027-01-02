"""Two uses of the same wires. The first result becomes seven new votes."""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, WaitLimit, lower
from streaming_transport import Opcode
from streaming_wire_cases import require

from . import bank, parallel
from .seven import Election, PEERS, program
from .seven_pins import ACCEPT, TAG, contacts, decision, links, response


def resident(low=8, *, tail=True):
    """Program 0x404c900000000039, 0x10400038, 2 at L = 8."""
    vote = Cell(low_cycles=low, last_low_enabled=1, last_high_enabled=1)
    keep = Cell(low_cycles=low, low_enabled=1, high_enabled=1)
    steps = [Instruction("stream", vote, Guard(3, 0, WaitLimit.misses(1)))]
    if tail:
        steps.append(Instruction("pulse", keep))
    return lower([*steps, Instruction("halt")])


@dataclass(frozen=True)
class Series:
    rounds: tuple[Election, ...]
    images: tuple
    wires: tuple
    plans: tuple
    periods: tuple
    stride: int
    tail: bool
    lag: int
    late: int | None

    @property
    def length(self):
        return self.stride*len(self.rounds)


def install(*rounds, tail=True, lag=0, late=None, listen=False):
    """No reload or reset between rounds. Device 8, if present, is only a listener."""
    require(0 < len(rounds) <= 64, "Choose a short series")
    low, fault = rounds[0].low, rounds[0].fault
    require(low <= 12 and all(e.low == low and e.fault == fault and not e.probe for e in rounds),
            "Keep one fault location and one program with L <= 12 and no probe")
    require(type(tail) is type(listen) is bool, "Bad configuration")
    images = (resident(low, tail=tail),)*7
    if listen:
        images += (program(False, 2*low+3),)
    wires = links(len(images), fault, lag, late)
    plans = tuple(bank.plans(images))
    wave = bytearray()
    start = 0
    for j, e in enumerate(rounds):
        counts = [1 if e.vote(i) else 2 for i in PEERS]
        bank.launch(plans, counts+([1] if listen else []), start)
        for p in plans:
            p.add(p.end, Opcode.EXCHANGE0, tag=TAG+j)
            p.add(p.end, Opcode.EXCHANGE0, tag=TAG+j)
            p.add(p.end, Opcode.RELEASE, tag=TAG+j)
        stride = plans[0].end-start
        start += stride
        if fault is not None:
            wave.extend(e.act(t-ACCEPT) for t in range(stride))
    job = Series(rounds, images, wires, plans, (1,)*len(images), stride, tail, lag, late)
    return parallel.Run(job, fault, bytes(wave))


def forecast(low, vote, first, second, tail):
    """Predict retained bit, pre-edge retention time and first time driving.

    vote=None is the disconnected listener. first and second are
    booleans, true if both banks are low at the corresponding sample.
    """
    t, u = low+1, 2*low+4
    if vote is None:
        return second, u+(5 if second else 3), None
    on = 2 if vote else None
    if not first:
        return False, t+3, on
    if not vote:
        on = t+5
        if not second:
            return False, u+3, on
    return True, (t if vote else u)+5+(low+3 if tail else 0), on


def inspect(run, traces):
    job = run.job
    contacts(run, traces, bytes(e.act(t-ACCEPT) for e in job.rounds for t in range(job.stride)))
    rows = []
    for j, e in enumerate(job.rounds):
        start = j*job.stride
        launch = start+ACCEPT
        low = e.low
        safe = (job.tail and job.lag+2 <= low and
                (job.late is None or e.act(low) == e.act(low+1)))
        end = 3*low+12
        decisions, recorded, samples = [], [], []
        for i, tr in enumerate(traces):
            frames = job.plans[i].frames[4*j:4*j+4]
            yes = decision([response(tr, *frame) for frame in frames], TAG+j)
            require(all(tr.column(k)[launch:launch+end] == bytes([v])*end
                        for k, v in [(5, 1), (6, 0), (7, 0)]), "Host active during vote")
            raw = tr.column(19)
            a, b = raw[launch+low+1], raw[launch+2*low+4]
            expected, done, on = forecast(low, e.vote(i) if i in PEERS else None, a == 0, b == 0, job.tail)
            require(yes == expected, f"Incorrect record on {i}")
            busy = bytearray(job.stride)
            busy[ACCEPT:ACCEPT+done-1] = b"\1"*(done-1)
            held = bytearray(job.stride)
            if on is not None:
                held[ACCEPT+on:ACCEPT+done] = b"\1"*(done-on)
            part = slice(start, start+job.stride)
            require(tr.column(14)[part] == busy and not any(tr.column(15)[part]),
                    f"Wrong deadline or levels on {i}")
            require(tr.column(16, True)[part] == held and not tr.column(16)[part][-1],
                    f"Wrong drive interval on {i}")
            if safe and i != e.fault:
                require((a == 0) == (b == 0) == yes == e.check(), f"Lost the collective answer on {i}")
            decisions.append(None if i == e.fault else yes)
            recorded.append(done)
            samples.append([a, b])
        rows.append(dict(decisions=decisions, retained=recorded, raw=samples, certified=safe))
    return dict(edges=sum(tr.start+tr.length for tr in traces),
                trace=parallel.identity(traces, job.periods), rounds=rows)


def pulse(*ticks):
    require(ticks and min(ticks) >= 0, "Need nonnegative pulse positions")
    return "".join("1" if k in ticks else "0" for k in range(max(ticks)+1))


def ballot(proposals=7, low=8, *, wave=None):
    """A says yes. Device 4 helps once. All honest B drivers say no by default."""
    return Election(proposals, 3, pulse(low+1) if wave is None else wave, low, False)


def examples():
    """One topology. Seven voters and an output-disconnected listener on the buses."""
    a, b = ballot(), ballot(wave="0")
    common = (a, b, ballot(1), ballot(0), ballot(127))
    yes, no = "111-1111", "000-0000"
    yield "same-image", install(*common, listen=True), [yes, no, yes, no, yes]
    yield "short", install(ballot(low=1), listen=True), ["111-0000"]
    yield "tight", install(ballot(low=2), listen=True), [yes]
    yield "no-tail", install(a, tail=False, listen=True), ["111-0000"]


def disturbances():
    """Variants requiring other fixed connections or propagation delays."""
    yield "limit", install(ballot(), lag=6, listen=True), ["111-1111"]
    yield "too-late", install(ballot(), lag=7, listen=True), ["111-0000"]
    # A different fault sample on 7 at the second contact, invisible to it at the first.
    vote = ballot(wave=pulse(8, 9, 19))
    veto = ballot(wave=pulse(19))
    yield "second", install(vote, veto, late=6, listen=True), ["111-1111", "000-0000"]


def decisions(row):
    return "".join("-" if bit is None else "1" if bit else "0" for bit in row["decisions"])
