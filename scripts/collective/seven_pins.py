"""Clock-by-clock checks for the seven-device agreement challenge."""
from dataclasses import dataclass

from streaming_transport import Code, Flags, Opcode, decode_response, require_accepted
from streaming_wire_cases import require

from . import bank, parallel, script_pins
from .seven import BANKS, PEERS, Election, ballot, program
from .slots import ACCEPT, TAG


@dataclass(frozen=True)
class Voting:
    ballot: Election
    tries: int
    ordinary: bool
    images: tuple
    wires: tuple
    plans: tuple
    length: int
    periods: tuple = (1,)*7


def links(size, fault, lag, late=None, cross=False):
    """First seven devices drive the voting buses. Any others only listen."""
    require(type(lag) is int and lag >= 0 and type(cross) is bool, "Bad wiring")
    require(late is None or (type(late) is int and late in range(size) and
            late != fault and fault is not None), "Need an honest receiver and a fault for skew")
    require(not cross or fault is not None, "Need a fault to cross wires")

    def bus(i, mask):
        return tuple(bank.Tap(j, 0, int(i == late) if j == fault else lag)
                     for j in PEERS if mask & (1 << j))

    # A passive short merges the entire banks, even while the bad driver
    # releases. An active copy of just its contribution would be different.
    masks = (127, 127) if cross else BANKS
    return tuple(tuple(bus(i, mask) for mask in masks) for i in range(size))


def install(e: Election, *, lag=0, late=None, tries=1, cross=False):
    """Only honest paths get lag. late delays the faulty path to one receiver.

    cross shorts the two banks together at the faulty contact.
    tries > 1 is a different, multi-sample program.
    """
    require(e.low+tries <= 40, "Leave time to decide before the START receipt clock")
    images = tuple(program(e.vote(i), e.low, e.probe, tries) for i in PEERS)
    plans = tuple(bank.plans(images))
    bank.launch(plans, (1,)*7, 0)
    for p in plans:
        p.add(p.end, Opcode.EXCHANGE0, tag=TAG)
        p.add(p.end, Opcode.EXCHANGE0, tag=TAG)
        p.add(p.end, Opcode.RELEASE, tag=TAG)

    wires = links(7, e.fault, lag, late, cross)
    ordinary = lag < e.low and late is None and not cross and tries == 1
    job = Voting(e, tries, ordinary, images, wires, plans, plans[0].end)
    wave = b"" if e.fault is None else bytes(e.act(t-ACCEPT) for t in range(job.length))
    return parallel.Run(job, e.fault, wave)


def response(tr, t, req, n):
    """A timeout of the ballot program is different from a rejected inspection."""
    samples = parallel.sample(tr, tr.start+t, n)
    require(samples[-106]["ready"] and not samples[-1]["ready"], "Bad READY handshake")
    packet = 0
    for pins in samples[-104:-1:2]:
        packet = 16*packet + pins["miso"]
    return require_accepted(decode_response(packet, req.sequence))


def decision(log, tag=TAG):
    """Check the entire lifecycle. Only the two inspection flags may vary."""
    start, a, b, release = log
    require(all(q.tag == tag and q.valid and q.code == Code.ACCEPTED and q.tx_free == 2 and
                not (q.data or q.tx_accepted or q.rx_start or q.rx_valid or q.rx_queued) for q in log),
            "Unexpected transfer tag, response or queue contents")
    require(start.flags == Flags.VALID | Flags.BUSY and release.flags == Flags.VALID and
            a.flags == b.flags and a.retained and not a.busy, "Lost retained decision")
    return not a.fault


def contacts(run, traces, expected):
    """Reconstruct every bank from pre-edge pads, replacing only the faulty output."""
    job = run.job
    outgoing = [bytes(b & 1 for b in tr.column(16, True)) for tr in traces]
    if run.fault is not None:
        require(run.action == expected, "Wrong adversarial stimulus")
        outgoing[run.fault] = expected

    resolved = {}

    def high(bus):
        if bus not in resolved:
            resolved[bus] = bytes(not any(t >= src.delay and outgoing[src.chip][t-src.delay]
                                          for src in bus) for t in range(job.length))
        return resolved[bus]

    for tr, (a, b) in zip(traces, job.wires, strict=True):
        require(tr.column(19) == bytes(x+2*y for x, y in zip(high(a), high(b), strict=True)),
                "Incorrect contact")


def inspect(run, traces):
    job, start = run.job, ACCEPT
    e = job.ballot
    first = start+e.sample
    last = first+job.tries-1
    contacts(run, traces, bytes(e.act(t-ACCEPT) for t in range(job.length)))
    decisions, stops, samples = [], [], []
    for i, tr in enumerate(traces):
        log = [response(tr, *frame) for frame in job.plans[i].frames]
        yes = decision(log)
        require(all(tr.column(col)[start:last+6] == bytes([val])*(last+6-start)
                    for col, val in [(5, 1), (6, 0), (7, 0)]), "Host active during ballot")
        raw = tr.column(19)
        hit = raw.find(0, first, last+1)
        require(yes == (hit >= 0), f"Wrong predicate on {i}")
        # The public BUSY signal falls *after* stop. States in Lean are pre-edge.
        stop = hit+4 if yes else last+2
        busy = bytes(start) + b"\1"*(stop-start) + bytes(tr.length-stop)
        require(tr.column(14) == busy and not any(tr.column(15)), f"Bad deadline or levels on {i}")
        expected = bytearray(tr.length)
        for t in range(start+2, stop+1):
            mark = e.probe and (t <= first+1 or (yes and t == stop))
            expected[t] = int(e.vote(i)) + 2*mark
        require(tr.column(16, True) == expected and not tr.column(16)[-1], f"Unexpected drive on {i}")
        script_pins.unserviced(i, ballot(e.vote(i), e.low, e.probe, job.tries), tr, 1,
                               outcome="completed" if yes else "timeout")
        decisions.append(yes if i != e.fault else None)
        stops.append(stop+1-start)
        samples.append(raw[first])
    if job.ordinary:
        prediction = e.check()
        require(set(decisions[i] for i in PEERS if i != e.fault) == {prediction},
                "Honest decisions do not agree with the single-sample theorem")
    return dict(trace=parallel.identity(traces, job.periods), edges=sum(tr.start+tr.length for tr in traces),
                decisions=decisions, retained=stops, raw=samples, ordinary=job.ordinary)
