"""Cross the feedback buses, keeping the physical select clocks and data lines separate."""
from dataclasses import replace

from streaming_ready_compile import Cell, Guard
from streaming_wire_cases import require

from . import bank, cadence
from .arbitration import PERIOD
from .arbitration_pins import (ACCEPT, OPEN, ORIGIN, START, TAG, Expect, combine, paired,
                               receiver, stream, tx)
from .arbitration_raw import send
from .bank import Tap
from .final_pins import match
from .handoff import Lookup, fault_case, fixed_price, labels, panel
from .inhibition_raw import simulate


def construct(tapes, trials):
    q = tapes[0].teams
    require(tapes[1].teams == q and tapes[0].select == tapes[1].select,
            "Incompatible banks")
    images, wires, sizes, offers, expected = [], [], [], [], []
    bases = [0, 3*q+1]
    buses = [tuple(Tap(j+i, 0) for i in range(q, 2*q))+(Tap(j+3*q, 2),) for j in bases]
    for z, (c, r) in enumerate(zip(tapes, trials, strict=True)):
        base = bases[z]
        require(len(images) == base and (z == 1 or "0" not in c.request), "Bank ordering")
        images += [tx(idle=1)]*q
        images += [stream(Cell(low_enabled=1), Guard(3, 3))]*q
        images += [stream(Cell(low_cycles=9, low_enabled=1), Guard(3, 0))]*q
        images.append(tx(2, 9, 1, 2, 4))
        sizes += [c.offers]*q+[c.active+1]*(2*q)+[c.slots]
        offers += [(base+i, c.private(i), -2, 4) for i in range(q)]
        offers.append((base+3*q, c.strobe, 0, PERIOD))

        private = [(Tap(base+i, 0), Tap(base+2*q+i, 0)) for i in range(q)]
        clock = (Tap(base+3*q, 0), Tap(base+3*q, 1))
        stopped = bytes(v & 3 for v in r.schedule)
        if z == 1:
            clock += (Tap(len(images), 0),)
            offers.append((len(images), c.request, -2, 4))
            images.append(tx())
            sizes.append(len(c.request))
            masks = send(c.request, 1, 2)[2:]
            gate = masks+bytes(c.close-len(masks))
            stopped = bytes(a | b for a, b in zip(stopped, gate, strict=True))
        wires += [OPEN]*q+[(y, clock) for y in private]+[(y, buses[1-z]) for y in private]
        wires += [OPEN]*(1+z)

        local = [bytes(x | y for x, y in zip(s, d, strict=True))
                 for s, d in zip(r.private, r.detector, strict=True)]
        expected += [Expect(c.clear-1, word) for word in r.private]
        expected += [Expect(a, v, combine(y, stopped)) for (a, _), v, y in
                     zip(r.dates, r.relay, local, strict=True)]
        expected += [Expect(b, v, combine(y, trials[1-z].broadcast)) for (_, b), v, y in
                     zip(r.dates, r.detector, local, strict=True)]
        expected.append(Expect(c.period-1, r.schedule))
        if z == 1:
            expected.append(Expect(len(masks)-1, gate))

    # A single private selector, two counters, a two-entry table and an ordinary RX.
    start = len(images)
    c, r = tapes[0], trials[0]
    meter = stream(Cell(high_enabled=1), Guard(3, 2), idle=2)
    images += [tx(2, 1, 3), meter, meter, tx(), receiver()]
    sizes += [len(c.select), 2, 2, 2]
    gate = (Tap(start, 0), Tap(start, 1))
    wires += [OPEN]+[(bus, gate) for bus in buses]
    wires += [OPEN, ((Tap(start+3, 0),), (Tap(start+1, 1), Tap(start+2, 1)))]
    offers += [(start, c.select, 2, 4), (start+3, "10", c.period+7, 4)]
    expected.append(Expect(c.period+1, r.strobe))
    markers = bytearray(c.close)
    for row in trials:
        require(row.strobe == r.strobe and row.table == "10", "Unshared selection")
        count = cadence.Meter(1, 2, 1).enables(c.close, row.hits)
        expected.append(Expect(row.sample-1, count, combine(row.broadcast, row.strobe)))
        for i, x in enumerate(count):
            markers[i] |= x & 2
    data = bytes(c.period+7)+send("10", 1, 2)
    lookup = data+bytes(c.close-len(data))
    sample = min(row.sample for row in trials)
    expected += [Expect(len(data)-1, lookup),
                 Expect(sample+4, bytes(c.close), combine(lookup, markers))]
    return images, wires, sizes, offers, expected


def check(runner, name, case, *, wrong=None):
    if wrong is None:
        tapes, trials = case.verify()
    else:
        tapes = wrong
        trials = simulate(*wrong)
    images, wires, sizes, offers, expected = construct(tapes, trials)
    scripts = bank.plans(images)
    bank.launch(scripts[:-1], sizes, 0)
    bank.launch(scripts[-1:], [1], ORIGIN+1-ACCEPT)
    counts = {}
    for i, word, offset, period in offers:
        counts[i] = len(word)
        bank.supply(scripts[i], TAG, 0, word, period, skew=ORIGIN+offset-START)
    c = tapes[0]
    release = ORIGIN+c.close
    for owner in scripts[:-1]:
        bank.close(owner, TAG, release)
    bank.close(scripts[-1], TAG, ORIGIN+c.period+36, 1)
    length = max(p.end for p in scripts)
    traces, replies, report = bank.execute(runner, "handoff-"+name, images, wires, scripts,
                                           length, joined=True)
    sample = ORIGIN+min(r.sample for r in trials)
    actual = max(r.exported for r in trials)
    goal = case.path()
    want = labels(case.size)[goal[case.hop+1]][case.bit]
    require((actual != want) == (wrong is not None), "Unexpected control outcome")
    for i, (tr, log, e) in enumerate(zip(traces, replies, expected, strict=True)):
        require(tr.stops() == [ORIGIN+e.stop], f"Port {i} stops {tr.stops()} vs {ORIGIN+e.stop}")
        require(not any(x.fault for x in log), "Unexpected fault")
        if i == len(traces)-1:
            got = bank.receipt(log, TAG, rx=1)
            inputs = tr.column(19)
            first = next(t for t in range(ORIGIN, release) if not inputs[t] & 2)
            require(first == sample and got == str(inputs[first] & 1) == str(actual),
                    "Earliest marker and actual RX reply")
        else:
            bank.receipt(log, TAG, tx=counts.get(i, 0))
        match(i, "enables", tr.column(16, True)[ORIGIN:release], e.pins)
        if e.inputs is not None:
            match(i, "inputs", tr.column(19)[ORIGIN:release], e.inputs)
    require(all(t == 736 for t in report["boot"]), "Boot price")
    report.update(addresses=case.size, hops=len(case.tables), hop=case.hop, bit=case.bit,
                  slots=c.slots, answer=actual, expected=want, sample=sample, path=goal,
                  buses=[r.broadcast[4:c.period:PERIOD].hex() for r in trials],
                  shift=0, release=release, stops=[ORIGIN+e.stop for e in expected],
                  tx_bits=sum(counts.values()), rx_bits=1, nets=2*c.teams+7, wall=736+length,
                  service=735*len(scripts)+sum(n for p in scripts for _, _, n in p.frames),
                  commands=sum(3+len(p.frames) for p in scripts),
                  frames=[[(t, req.packet) for t, req, _ in p.frames] for p in scripts])
    return report


def handoff_small(runner):
    fs = ((1, 0), (1, 1), (0, 0))
    return [check(runner, f"small-{hop}", Lookup(0, fs, hop, 0)) for hop in range(3)]


def handoff_faults(runner):
    results = []
    for early in (True, False):
        x, broken, at = fault_case(early)
        a = check(runner, f"reverse-{at}", x)
        b = check(runner, f"reverse-{at}-wrong", x, wrong=broken)
        paired(a, b, 6*x.size+1, 1 << (63-at))
        results.extend([a, b])
    return results


def handoff_row(runner):
    fs = ((1, 2, 0), (2, 2, 0), (1, 0, 1))
    a = Lookup(1, fs, 1, 1)
    b = replace(a, tables=(fs[0], (2, 2, 1), fs[2]))
    left = check(runner, "row-a", a)
    right = check(runner, "row-b", b)
    # Second hop, sender R, row 2. Code 001 becomes 010.
    paired(left, right, 12, (1 << 42)+(1 << 39))
    require(left["answer"] == 0 and right["answer"] == 1, "Private row edit")
    return [left, right]


def handoff_panel(runner):
    fs = panel()
    a, b = (check(runner, f"panel-{x}", Lookup(x, fs, 15, 0)) for x in (0, 1))
    # Initial request only. 0000011111 becomes 0000101111 in the first upload.
    paired(a, b, 6*252+2, (1 << 51)+(1 << 48))
    require(all(x != y for x, y in zip(a["path"], b["path"], strict=True)),
            "Unexpected path merger")
    require(a["answer"] == 0 and b["answer"] == 1 and a["sample"]-b["sample"] == 4,
            "Wrong selected bit or sample")
    for report in (a, b):
        lower = fixed_price(252, 16)
        require(report["wall"] == 6115 and report["edges"] == 6115*1520 and
                4*report["wall"]+2331 == lower, "Fixed-message comparison")
        report.update(one_batch_lower=lower)
    return [a, b]
