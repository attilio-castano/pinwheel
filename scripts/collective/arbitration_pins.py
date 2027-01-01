"""Joint cold boot, fixed host schedules, and pulse-by-pulse checks for arbitration.

Only uploaded cells, per-port command packets and passive wiring enter the
source run. Times used to predict the returned traces are relative to ORIGIN.
"""
from dataclasses import dataclass, replace

from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import Code, Opcode, decode_request, decode_response
from streaming_wire_cases import require

from . import arbitration_raw as raw
from . import bank, cadence
from .arbitration import Contest, PERIOD, lower_bits
from .bank import Tap
from .cadence_pins import ACCEPT, receiver
from .feedback_pins import START
from .final_pins import match
from .lanes import TAG
from .programs import HALT, binary

ORIGIN = START+2
OPEN = ((), ())


def stream(cell, guard=None, idle=0):
    return lower([Instruction("stream", cell, guard), HALT], idle_enabled=idle)


def tx(low=1, high=2, mask=0, other=0, idle=0):
    return stream(Cell(low_cycles=low, high_cycles=high, low_enabled=mask, high_enabled=other,
                       transmit=True, tx_enable_mode=True), idle=idle)


@dataclass(frozen=True)
class Expect:
    stop: int
    pins: bytes
    inputs: bytes | None = None


def combine(x, y):
    """Each argument is true on a sink, not on a release."""
    return bytes(3-bool(i)-2*bool(j) for i, j in zip(x, y, strict=True))


def transcript(plan, n):
    """Optional additional listener. Sample raw B at offset four in *every* slot."""
    bank.launch([plan], [n], ORIGIN-ACCEPT)
    for i in range(0, n, 32):
        first = ORIGIN+PERIOD*min(i+32, n)-64
        plan.add(max(first, plan.end), Opcode.EXCHANGE0, tag=TAG, rx_ack=i)
    plan.add(plan.end, Opcode.EXCHANGE0, tag=TAG, rx_ack=n)
    plan.add(plan.end, Opcode.RELEASE, tag=TAG)


def collect(replies, cable):
    require(all(r.valid and r.tag == TAG and r.code == Code.ACCEPTED and
                not r.fault and not r.tx_accepted for r in replies), "Listener receipts")
    require(replies[0].busy and not replies[-1].busy and not replies[-1].retained,
            "Listener release")
    bits = []
    for r in replies[1:-2]:
        require(r.rx_start == len(bits) and r.rx_valid == min(32, len(cable)-len(bits)),
                "Listener RX window")
        bits.extend(not bit for bit in r.rx_bits)
    ack = replies[-2]
    require(ack.retained and ack.rx_start == len(bits) == len(cable) and
            not ack.rx_valid and bytes(bits) == cable, "Listener transcript or ack")
    return binary(bits)


def layout(c, r, shift, request, listen):
    """The optional request port vetoes only the first S tick in a data slot."""
    q, n, stop = c.teams, c.active, c.period
    # Private offers, relays, detectors, S, [requests], [listener], select, count, table, RX.
    images = [tx(idle=1)]*q
    images += [stream(Cell(low_enabled=1), Guard(3, 3))]*q
    images += [stream(Cell(low_cycles=9, low_enabled=1), Guard(3, 0))]*q
    images.append(tx(2, 9, 1, 2, 4))
    values = [(i, c.private(i), -2, 4) for i in range(q)]
    values.append((3*q, c.strobe, 0, PERIOD))
    sizes = [c.offers]*q+[n+1]*(2*q)+[c.slots]
    private = [(Tap(i, 0), Tap(2*q+i, 0)) for i in range(q)]
    bus = tuple(Tap(i, 0) for i in range(q, 2*q))+(Tap(3*q, 2),)
    clock = (Tap(3*q, 0), Tap(3*q, 1))
    closed = bytes(x & 3 for x in r.schedule)
    tail = []
    if request is not None:
        clock += (Tap(len(images), 0),)
        values.append((len(images), request, -2, 4))
        images.append(tx())
        sizes.append(len(request))
        motion = raw.send(request, 1, 2)[2:]
        pins = motion+bytes(c.close-len(motion))
        tail.append(Expect(len(motion)-1, pins))
        closed = bytes(a | b for a, b in zip(closed, pins, strict=True))
    wires = [OPEN]*q+[(y, clock) for y in private]+[(y, bus) for y in private]
    wires += [OPEN]*(1+int(request is not None))
    if listen:
        images.append(stream(Cell(low_cycles=4, high_cycles=7, receive=True)))
        wires.append((bus, ()))
        tail.append(Expect(stop+2, bytes(c.close), combine(r.broadcast, bytes(c.close))))
    index = len(images)
    images += [tx(2, 1, 3), stream(Cell(high_enabled=1), Guard(3, 2), idle=2), tx(), receiver()]
    sizes += [len(c.select), c.count+1, len(r.table)]
    wires += [OPEN, (bus, (Tap(index, 0), Tap(index, 1))), OPEN,
              ((Tap(index+2, 0),), (Tap(index+1, 1),))]
    values += [(index, c.select, 2+shift, 4), (index+2, r.table, stop+7, 4)]

    local = [bytes(a | b for a, b in zip(s, d, strict=True))
             for s, d in zip(r.private, r.detector, strict=True)]
    expect = [Expect(c.clear-1, word) for word in r.private]
    expect += [Expect(a, p, combine(y, closed)) for (a, _), p, y in
               zip(r.dates, r.relay, local, strict=True)]
    expect += [Expect(b, p, combine(y, r.broadcast)) for (_, b), p, y in
               zip(r.dates, r.detector, local, strict=True)]
    expect.append(Expect(stop-1, r.schedule))
    expect += tail
    count = cadence.Meter(1, c.count+1, 1).enables(c.close, r.hits)
    table = bytes(stop+7)+raw.send(r.table, 1, 2)
    lookup = table+bytes(c.close-len(table))
    expect += [Expect(stop+1+shift, r.strobe),
               Expect(r.sample-1, count, combine(r.broadcast, r.strobe)),
               Expect(len(table)-1, lookup),
               Expect(r.sample+4, bytes(c.close), combine(lookup, bytes(x & 2 for x in count)))]
    return images, wires, sizes, values, expect


def exercise(runner, name, c, r, *, shift=0, request=None, listen=False):
    images, wires, counts, values, expected = layout(c, r, shift, request, listen)
    plans = bank.plans(images)
    stream = len(plans)-5 if listen else None
    bank.launch([p for i, p in enumerate(plans[:-1]) if i != stream], counts, 0)
    bank.launch(plans[-1:], [1], ORIGIN+1-ACCEPT)
    offers = {}
    for i, word, at, period in values:
        offers[i] = len(word)
        bank.supply(plans[i], TAG, 0, word, period, skew=ORIGIN+at-START)
    release = ORIGIN+c.close
    for i, plan in enumerate(plans[:-1]):
        if i == stream:
            transcript(plan, c.slots)
        else:
            bank.close(plan, TAG, release)
    bank.close(plans[-1], TAG, ORIGIN+c.period+32+4*c.count, 1)
    length = max(p.end for p in plans)
    traces, replies, report = bank.execute(runner, name, images, wires, plans, length, joined=True)
    date = ORIGIN+r.sample
    full = r.broadcast[4:c.period:PERIOD]
    for i, (tr, log, e) in enumerate(zip(traces, replies, expected, strict=True)):
        require(tr.stops() == [ORIGIN+e.stop], f"Port {i} stops {tr.stops()} vs {ORIGIN+e.stop}")
        require(not any(x.fault for x in log), f"Fault on {i}")
        if i == stream:
            report["captured"] = collect(log, full)
        elif i == len(traces)-1:
            received = bank.receipt(log, TAG, rx=1)
            inputs = tr.column(19)
            first = next(t for t in range(ORIGIN, release) if not inputs[t] & 2)
            require(first == date and received == str(inputs[first] & 1) == str(r.exported),
                    "Marker or parity export")
        else:
            bank.receipt(log, TAG, tx=offers.get(i, 0))
        match(i, "enables", tr.column(16, True)[ORIGIN:release], e.pins)
        if e.inputs is not None:
            match(i, "inputs", tr.column(19)[ORIGIN:release], e.inputs)
    require(all(k == 736 for k in report["boot"]), "Unexpected boot cost")
    report.update(parties=c.teams, slots=c.slots, active=c.active, decisions=binary(full),
                  answer=r.exported, expected=r.expected, payload=c.replies,
                  sample=date, shift=shift, release=release,
                  stops=[ORIGIN+e.stop for e in expected], tx_bits=sum(offers.values()),
                  rx_bits=1+int(listen)*c.slots, nets=c.teams+5, wall=736+length,
                  service=735*len(plans)+sum(n for p in plans for _, _, n in p.frames),
                  commands=sum(3+len(p.frames) for p in plans),
                  frames=[[(t, req.packet) for t, req, _ in p.frames] for p in plans])
    return report


def contest(runner, key, c, *, shift=0, wrong=False, listen=False):
    r = raw.measure(c, shift, wrong=wrong)
    report = exercise(runner, "contest-"+key, c, r, shift=shift, listen=listen)
    report.update(maxima=c.maxima, leaders=c.leaders,
                  scores=[c.read_clocks(*d) for d in r.dates],
                  opposed=c.opposed if c.flags else ())
    return report


def paired(a, b, owner, mask):
    """Exactly one change in one data packet. No observer other than RX changes any reply."""
    for k in ("programs", "boot", "commands", "service", "wall", "nets", "release",
              "tx_bits", "rx_bits", "shift"):
        require(a[k] == b[k], f"Changed {k}")
    edits = []
    for i, (u, v) in enumerate(zip(a["frames"], b["frames"], strict=True)):
        for (t, x), (s, y) in zip(u, v, strict=True):
            require(t == s, "Input-dependent request time")
            if x != y:
                left, right = decode_request(x), decode_request(y)
                require(left.opcode == Opcode.EXCHANGE64 and mask < 2**64, "Control field")
                edits.append((i, left.logical ^ right.logical))
    require(edits == [(owner, mask)], f"Unexpected edits: {edits}")
    changes = []
    for i, (u, v) in enumerate(zip(a["packets"], b["packets"], strict=True)):
        for j, (x, y) in enumerate(zip(u, v, strict=True)):
            if x != y:
                left, right = (decode_response(int(s, 16)) for s in (x, y))
                require(left.rx_valid == 1 and replace(left, data=1-left.data) == right,
                        "Changed reply outside the RX bit")
                changes.append((i, j))
    want = [(len(a["packets"])-1, 1)] if a["answer"] != b["answer"] else []
    require(changes == want, "Unexpected reply changes")


def arbitration_small(runner):
    seq = []
    for i, c in enumerate((Contest(1, ((0,), (0,))), Contest(1, ((1,), (0,))),
                           Contest(2, ((1, 2), (2, 1), (3, 0))))):
        seq.append(contest(runner, f"small-{i}", c))
    return seq


def arbitration_controls(runner):
    c = Contest(2, ((1, 2), (2, 1), (3, 0)))
    a = contest(runner, "reader-0", c, listen=True)
    b = contest(runner, "reader-1", c, shift=1, wrong=True, listen=True)
    require(a["captured"] == b["captured"] and a["scores"] == b["scores"] and
            a["payload"] == b["payload"] and a["answer"] != b["answer"], "Moved auction")
    return [a, b]


def arbitration_flags(runner):
    c = Contest(8, ((128, 255, 127, 32, 255), (127, 255, 128, 63, 0), (0, 255, 1, 45, 255)))
    a = contest(runner, "repeat", c, listen=True)
    flags = replace(c, flags=("10000", "11100", "00001"))
    b = contest(runner, "flags", flags, listen=True)
    require(b["payload"] == (1, 1, 1, 0, 1) and b["opposed"] == (0, 1, 0, 1, 1),
            "Post-auction votes")
    return [a, b]


def bids(q, low):
    require(q >= 3 and low in (0, 1), "Panel parameters")
    # All trailing offers lose both contests. Close prefixes exercise late suppression.
    top = 1 << 47
    rows = ((top+3, top-1), (top-1, top+low))
    return Contest(48, rows+tuple((top+2-i, top-i) for i in range(2, q)))


def panel(runner, q):
    a, b = (contest(runner, f"panel-{q}-{i}", bids(q, i)) for i in range(2))
    # Last bit of contest two is at offers 288,289, zero-based and MSB first.
    paired(a, b, 1, 3 << 30)
    require(a["scores"] == b["scores"] and a["leaders"] == b["leaders"] == ((0,), (1,))
            and a["answer"] == 1 and b["answer"] == 0, "Unexpected contest result")
    require(a["stops"][:-3] == b["stops"][:-3] and
            a["stops"][-3]-b["stops"][-3] == a["sample"]-b["sample"] == 4,
            "Unrelated stop moved")
    require([j for j, (x, y) in enumerate(zip(a["decisions"], b["decisions"], strict=True))
             if x != y] == [96], "Unexpected change to broadcast decisions")
    return [a, b]


def arbitration_pilot(runner):
    return panel(runner, 4)


def arbitration_panel(runner):
    pair = panel(runner, 512)
    lower = lower_bits(512, 2, 2**48)
    for r in pair:
        require(r["wall"] == 4055 < 4429 <= lower and r["edges"] == 4055*1541, "Panel price")
        r["one_batch_lower"] = lower
    return pair
