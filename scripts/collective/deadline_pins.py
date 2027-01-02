"""Raw deadline counter witnesses and a private sponsor read on the first idle marker."""
from dataclasses import asdict, replace

from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import Opcode, decode_request, decode_response
from streaming_wire_cases import require

from . import bank, deadline_raw, deadline_table, sample_line
from .arbitration_pins import OPEN, tx
from .bank import Tap
from .cadence_pins import ACCEPT, receiver
from .deadlines import Profile, correlation
from .feedback_pins import START
from .final_pins import match
from .lanes import TAG
from .programs import HALT
from .sample_line_pins import sender

ORIGIN = 350


def counter(c):
    m = c.meter
    require(ACCEPT+m.low+1 <= ORIGIN, "Late listener")
    gate = Cell(low_cycles=m.low, high_cycles=m.high, high_enabled=1)
    words = [Instruction("stream", gate, Guard(1, 0))]
    if c.extra:
        low = min(256, c.extra-3)
        words.append(Instruction("pulse", Cell(low_cycles=low, high_cycles=c.extra-2-low)))
    return lower(words+[HALT], idle_enabled=2)


def run(runner, name, p, teams, policies, *, pulse, lags=(0, 1), delays=None, wrong=False):
    taps = tuple(i % 2 for i in p.ranks) if delays is None else delays
    r = deadline_raw.read(p, teams, lags, taps, policies, pulse=pulse, wrong=wrong)
    a = len(teams)
    b = a+len(r.counters)
    offers = tuple((lane, veto) for veto in policies for lane in deadline_table.plan(p))
    images = ([sender()]*a + [counter(c) for c in r.counters]
              + [tx(1, lane.period-2) for lane, _ in offers] + [receiver()])
    triggers = tuple(Tap(a+i, 1, taps[i]) for i in p.ranks)
    calendar = tuple(Tap(i, 0) for i in range(a))
    data = tuple(Tap(b+i, 0) for i in range(len(offers)))
    wires = [OPEN]*a+[(calendar, ())]*len(r.counters)+[OPEN]*len(offers)+[(data, triggers)]
    scripts = bank.plans(images)
    sizes = ([len(w) for w in r.offers]+[c.meter.credits for c in r.counters]
             + [len(lane.cells) for lane, _ in offers])
    bank.launch(scripts[:-1], sizes, 0)
    bank.launch(scripts[-1:], [1], ORIGIN+1-ACCEPT)
    for owner, word, lag in zip(scripts[:a], r.offers, lags, strict=True):
        bank.supply(owner, TAG, 0, word, 4, skew=ORIGIN+lag-START)
    expected = [sample_line.drive(w, k, r.length) for w, k in zip(r.offers, lags, strict=True)]
    expected.extend(r.pulses)
    stops = [4*len(w)+k-1 for w, k in zip(r.offers, lags, strict=True)]+list(r.stamps)
    for i, (lane, veto) in enumerate(offers, b):
        t = r.epoch+lane.start
        word = lane.word(veto)
        # A three-tick stream is served by the first packet alone.
        require(lane.period == 4 or len(word) <= 64, "Would require another packet")
        bank.supply(scripts[i], TAG, 0, word, 4, skew=ORIGIN+t-START)
        expected.append(lane.emit(veto, r.epoch, r.length))
        stops.append(t+len(word)*lane.period-1)
    stops.append(r.at+4)
    expected.append(bytes(r.length))
    release = ORIGIN+r.length
    for i, script in enumerate(scripts):
        bank.close(script, TAG, release, int(i == len(scripts)-1))
    length = max(h.end for h in scripts)
    traces, logs, report = bank.execute(runner, "deadlines-"+name, images, wires, scripts,
                                        length, joined=True)
    for i, (tr, log, stop, pins) in enumerate(zip(traces, logs, stops, expected, strict=True)):
        require(tr.stops() == [ORIGIN+stop], f"Stop {i}: {tr.stops()} vs {ORIGIN+stop}")
        require(not any(x.fault for x in log), "Unexpected fault")
        match(i, "enable", tr.column(16, True)[ORIGIN:release], pins)
        raw = tr.column(19)[ORIGIN:release]
        if a <= i < b:
            bank.receipt(log, TAG)
            match(i, "calendar", raw, bytes(3-x for x in r.line))
        elif i == len(traces)-1:
            bit = bank.receipt(log, TAG, rx=1)
            both = bytes(3-x-2*y for x, y in zip(r.policy, r.triggers, strict=True))
            match(i, "readout", raw, both)
            require(bit == str(int(r.answer)) == str(raw[r.at] & 1), "Policy read")
        else:
            bank.receipt(log, TAG, tx=sizes[i])
    report.update(profile=asdict(p), pulse=pulse, teams=a, sponsors=len(policies), taps=taps,
                  lags=lags, q=r.reserve, key=r.key, sample=ORIGIN+r.at, answer=int(r.answer),
                  expected=int(r.expected), stops=[ORIGIN+t for t in stops], release=release,
                  tx_bits=sum(sizes[:a])+sum(sizes[b:]), rx_bits=1, nets=3,
                  wall=max(report["boot"])+length,
                  commands=sum(1+len(im.words)+len(h.frames)
                               for im, h in zip(images, scripts, strict=True)),
                  service=sum(bank.cold_size(im.words)-1 for im in images)+sum(
                      m for h in scripts for _, _, m in h.frames),
                  frames=[[(t, req.packet) for t, req, _ in h.frames] for h in scripts])
    return report


def paired(a, b, owner, bits, *, late=False):
    for k in ("programs", "boot", "wall", "commands", "service", "release", "tx_bits", "taps"):
        require(a[k] == b[k], f"Schedule changed {k}")
    changed = 0
    for i, (u, v) in enumerate(zip(a["frames"], b["frames"], strict=True)):
        for (t, x), (s, y) in zip(u, v, strict=True):
            left, right = decode_request(x), decode_request(y)
            require(s-t == int(late and i == owner and left.opcode == Opcode.EXCHANGE64),
                    "Unexpected service shift")
            if x != y:
                mask = left.logical ^ right.logical
                require(i == owner and left.opcode == Opcode.EXCHANGE64 and 0 < mask < 2**64,
                        "Non-data edit")
                changed += mask.bit_count()
    require(changed == bits, f"Changed {changed} offer bits")
    replies = []
    for i, (u, v) in enumerate(zip(a["packets"], b["packets"], strict=True)):
        for j, (x, y) in enumerate(zip(u, v, strict=True)):
            if x != y:
                before, after = (decode_response(int(s, 16)) for s in (x, y))
                require(before.rx_valid == 1 and replace(before, data=1-before.data) == after,
                        "Non-RX change")
                replies.append((i, j))
    require(a["answer"] != b["answer"] and replies == [(len(a["packets"])-1, 1)],
            "Expected only a single RX bit change")

def deadlines_small(runner):
    p = Profile(4, 9)
    policies = ({(1, 2)}, {(0, 0), (3, 3)})
    seq = []
    for k in (0, 1):
        a, b = (run(runner, f"tiny-{k}-{x}", p, correlation(4, bool(x)), policies,
                    pulse=bool(k)) for x in (0, 1))
        paired(a, b, 1, 2)
        seq.extend((a, b))
    extra = run(runner, "veto", p, correlation(4, True),
                (policies[0], policies[1] | {(1, 3)}), pulse=False)
    paired(seq[1], extra, 8, 1)
    seq.append(extra)
    require(seq[3]["wall"]-seq[1]["wall"] == 249, "Pulse setup and reserve")
    return seq


def deadlines_direct(runner):
    p = Profile(16, 63, 3)
    pair = [run(runner, f"direct-{x}", p, correlation(16, bool(x)), ({(1, 2)},),
                pulse=False, lags=(1, 1), delays=(1,)*17) for x in (0, 1)]
    paired(*pair, 1, 2)
    return pair


def deadlines_dense(runner):
    p = Profile(23, 127, 2)
    cases = []
    for i in range(3):
        args = correlation(23, i > 0), ({(1, 2)},)
        cases.append(run(runner, f"dense-{i}", p, *args, pulse=True,
                         lags=(int(i == 2), 1), delays=(1,)*24, wrong=i == 2))
    a, b, c = cases
    paired(a, b, 1, 2)
    paired(b, c, 0, 0, late=True)
    require(a["sample"] == b["sample"]+2 == c["sample"]+1 and
            (a["answer"], b["answer"], c["answer"]) == (0, 1, 0), "Two-tick policy margin")
    return cases


def deadlines_count(runner):
    p = Profile(31, 121, labeled=False)
    row = (1,)+(32,)*30
    pair = [run(runner, f"count-{i}", p, (row, row[::-1] if i else row), ({(31, 0)},),
                pulse=True) for i in (0, 1)]
    paired(*pair, 1, 62)
    require([q["key"] for q in pair] == [(30, 0), (31, 0)], "Maximum drop count")
    return pair
