"""One sender net, an idle marker used as a clock and a shared decision line."""
from dataclasses import asdict, replace
from itertools import product

from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import Opcode, decode_request, decode_response
from streaming_wire_cases import require

from . import bank, cadence, repair, sample_line
from .feedback_pins import START
from .final_pins import match
from .lanes import TAG
from .programs import HALT
from .sample_line_pins import sender
from .stages import resolve
from .stages_pins import distribute

ACCEPT = 90


def observer(meter):
    gate = Cell(low_cycles=meter.low, high_cycles=meter.high, high_enabled=1)
    require(ACCEPT+meter.low+1 <= START, "Guard not ready at first slot")
    return lower([Instruction("stream", gate, Guard(1, 0)), HALT], idle_enabled=2)


def receiver():
    return lower([Instruction("stream", Cell(receive=True), Guard(2, 0)), HALT])


def trial(runner, name, rows, n, tests, *, lags=None, delays=None, wrong=False):
    # Only static dimensions and public choices configure the host.
    count, width = len(rows), len(rows[0])
    lags = lags if lags is not None else (0,)*count
    delays = delays if delays is not None else (0,)*(len(tests)+1)
    vote = cadence.read(rows, lags, n, tests, delays, wrong=wrong)
    meters = vote.meters
    images = [sender()]*count+[observer(m) for m in meters]+[receiver()]
    wires = [((), ())]*count+[(tuple(bank.Tap(i, 0) for i in range(count)), ())]*len(meters)
    clock, *data = [bank.Tap(count+j, 1, d) for j, d in enumerate(delays)]
    wires.append((tuple(data), (clock,)))
    plans = bank.plans(images)
    bank.launch(plans[:-1], [width]*count+[m.credits for m in meters], 0)
    bank.launch(plans[-1:], [1], START+1-ACCEPT)
    for plan, word, lag in zip(plans[:count], rows, lags, strict=True):
        bank.supply(plan, TAG, 0, word, 4, skew=lag)
    release = START+vote.deadline
    for i, plan in enumerate(plans):
        bank.close(plan, TAG, release, int(i == len(plans)-1))
    length = max(plan.end for plan in plans)
    traces, replies, report = bank.execute(runner, "cadence-"+name, images, wires, plans, length)
    at = START+vote.at
    stops = tuple(START+4*width+lag-1 for lag in lags)
    stops += tuple(START+x for x in vote.stops)+(at+4,)
    for i, (tr, log, stop) in enumerate(zip(traces, replies, stops, strict=True)):
        require(tr.stops() == [stop], f"Chip {i} stop {tr.stops()} vs {stop}")
        if i < count:
            bank.receipt(log, TAG, tx=width)
            pins = sample_line.drive(rows[i], lags[i], vote.deadline)
        elif i < count+len(meters):
            bank.receipt(log, TAG)
            j = i-count
            pins = meters[j].enables(vote.deadline, vote.raw.hits[j])
            match(i, "calendar", tr.column(19)[START:release], bytes(3-x for x in vote.raw.low))
        else:
            raw = tr.column(19)
            received = bank.receipt(log, TAG, rx=1)
            first = next(j for j in range(START+3, release) if raw[j] & 2 == 0)
            require(at == first and received == str(raw[at] & 1) == str(int(vote.bit)),
                    "Marker, sample or export")
            pins = bytes(vote.deadline)
        match(i, "drive", tr.column(16, before=True)[START:release], pins)
    report.update(senders=count, slots=width, rules=tests, delays=delays, lags=lags, n=n,
                  meters=[asdict(m) for m in meters], expected=vote.expected, answer=vote.bit,
                  losses=vote.losses, capacity=vote.capacity, stops=stops, sample=at,
                  nets=3, tx_bits=count*width, rx_bits=1, release=release,
                  wall=max(report["boot"])+length,
                  commands=sum(1+len(im.words)+len(plan.frames)
                               for im, plan in zip(images, plans, strict=True)),
                  frames=[[(t, req.packet) for t, req, _ in plan.frames] for plan in plans])
    return report


def paired(a, b, *, cable=False):
    """Inspect all request fields and all response bits except the RX datum and its CRC."""
    for k in ("programs", "boot", "wall", "commands", "nets", "release", "lags", "rules", "n"):
        require(a[k] == b[k], f"Changed {k}")
    require((a["delays"] != b["delays"]) == cable, "Changed cable test")
    edits = []
    for i, (u, v) in enumerate(zip(a["frames"], b["frames"], strict=True)):
        for (t, x), (s, y) in zip(u, v, strict=True):
            require(t == s, "Moved request")
            if x != y:
                left, right = decode_request(x), decode_request(y)
                diff = left.logical ^ right.logical
                require(i < a["senders"] and left.opcode == Opcode.EXCHANGE64 and
                        diff >> 64 == 0, "Changed control field")
                edits.append((i, t, diff.bit_count()))
    require(bool(edits) != cable, "Unexpected TX edits")
    changed = []
    for i, (p, q) in enumerate(zip(a["packets"], b["packets"], strict=True)):
        for j, (x, y) in enumerate(zip(p, q, strict=True)):
            if x != y:
                left, right = (decode_response(int(s, 16)) for s in (x, y))
                require(left.rx_valid == 1 and replace(left, data=1-left.data) == right,
                        "Response change outside RX data")
                changed.append((i, j))
    expected = [] if a["answer"] == b["answer"] else [(len(a["packets"])-1, 1)]
    require(changed == expected, "Wrong reply changed")
    return edits


def cadence_controls(runner):
    seq = []
    for closed in (3, 2):
        rows = (repair.block(12, 12-closed),)
        tests = ((3, 0),)
        def case(delays, wrong):
            name = f"margin-{closed}-{delays[0]}{delays[1]}"
            return trial(runner, name, rows, 17, tests, lags=(1,), delays=delays, wrong=wrong)
        block = [case(d, False) for d in product(range(2), repeat=2)]
        block.append(case((2, 0) if closed == 3 else (0, 3), True))
        for item in block[1:]:
            paired(block[0], item, cable=True)
        seq.extend(block)
    seq.append(trial(runner, "closed", ("1"*9+"000",), 17, ((3, 0),)))
    return seq


def private(maxima):
    return tuple("".join(repair.block(13, 13-g) for g in row)+"000" for row in maxima)


def cadence_maxima(runner):
    ballots = (private(((6, 5, 4), (5, 12, 6))), private(((8, 7, 6), (6, 8, 8))))
    pair = [trial(runner, f"max-{j}", rows, 43, ((2, 0), (3, 0)),
                  lags=(0, 1), delays=(1, 0, 1)) for j, rows in enumerate(ballots)]
    paired(*pair)
    require([r["capacity"] for r in pair] == [18, 18] and
            [r["answer"] for r in pair] == [True, False], "GCD comparison")
    return pair


def contrasts(period):
    if period == 56:
        a, b = repair.two_blocks(7, 8)
        return 166, (7, 8), (a+"0", b+"0")
    require(period == 60, "Unknown contrast")
    a = repair.grants(180, (1, *range(60, 180)))
    b = repair.independent((3, 4, 5), (1, 1, 1))
    return 238, (3, 4, 5), (a+"0"*24, b+"0"*24)


def cadence_joint(runner):
    seq = []
    for period in (56, 60):
        n, ks, words = contrasts(period)
        for joint in (False, True):
            tests = tuple((k, 1) for k in ks + ((period,) if joint else ()))
            pair = []
            for j, w in enumerate(words):
                rows = distribute(w, (0, 1, 2), 3)
                name = f"joint-{period}-{int(joint)}-{j}"
                require(w == resolve(rows) and all(w != word for word in rows), "Private split")
                pair.append(trial(runner, name, rows, n, tests, lags=(1, 0, 1),
                                  delays=(1,)+(0,)*len(tests)))
            paired(*pair)
            require(pair[0]["sample"] == pair[1]["sample"] and
                    pair[0]["answer"] and pair[1]["answer"] != joint, "Wrong joint result")
            if joint:
                gap = 224 if period == 56 else 480
                require(pair[0]["stops"][-2]-pair[1]["stops"][-2] == gap and
                        pair[0]["stops"][:-2] == pair[1]["stops"][:-2], "Wrong joint marker")
            else:
                require(pair[0]["stops"] == pair[1]["stops"], "Separate clocks differ")
            seq.extend(pair)
    return seq


def cadence_scale(runner):
    words = tuple(repair.block(3969, 65+j)+repair.block(3969, 65-j) for j in (0, 1))
    seq = []
    for t in range(2):
        pair = [trial(runner, f"scale-{t}-{j}", distribute(w, range(8), 8),
                      7943, ((61, 0), (64, 0)), lags=(1, 0)*4, delays=(t, 1-t, 1-t))
                for j, w in enumerate(words)]
        edits = paired(*pair)
        require(len(edits) == 2 and sum(e[2] for e in edits) == 2, "Unexpected TX changes")
        require(pair[0]["sample"] == pair[1]["sample"] and pair[0]["answer"]
                and not pair[1]["answer"], "Large alignment")
        seq.extend(pair)
    return seq
