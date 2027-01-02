"""Load one image per role, run fixed host scripts and check the whole wire."""
from dataclasses import asdict, replace

from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import Opcode
from streaming_wire_cases import require

from . import bank
from .products import Chain
from .rules import HALT, LOW, Circuit, Offer, Rule, check, evaluate, hold, ticks, transmit, wait


def script(plans, c, offer, base, tag, shift):
    tx = offer.tx(c)
    for plan, n, d, word in zip(plans, c.counts, (0, *shift), tx, strict=True):
        plan.add(base+d, Opcode.START, expected_generation=1, bit_count=n)
        if word:
            bank.supply(plan, tag, base+d, word, c.period)
    bank.close(plans[0], tag, base+c.length, c.width+1, offset=c.width+1)
    for plan in plans[1:]:
        bank.close(plan, tag, base+c.length)
    return max(p.end for p in plans)


def inspect(ports, logs, c, offer, tag, base, w, recovery):
    for i, (pt, log, word) in enumerate(zip(ports, logs, offer.tx(c), strict=True)):
        actual = pt.column(16, True)[base:base+c.length]
        if actual != w.driven[i]:
            t = next(j for j in range(c.length) if actual[j] != w.driven[i][j])
            raise RuntimeError(f"Chip {i} pre-edge {t} enabled {actual[t]}, expected {w.driven[i][t]}")
        require(pt.column(19)[base:base+c.length] == w.raw, f"Chip {i} input")
        bits = bank.receipt([r for r in log if r.tag == tag], tag, len(word), len(word) if not i else 0)
        if i == 0:
            rx = bits
    payload = w.logical.translate(str.maketrans("01", "10"))
    require(rx == ("0" if recovery else "1")+payload, "Unexpected transcript")
    return dict(offer=asdict(offer), tag=tag, base=base, expected=evaluate(c, offer),
                data=w.logical, rx=rx, delay=w.delays, stopped=w.stopped)


def run(runner, name, c, offers, *, shift=None, recovery=True, wrong=None):
    images = c.images(recovery)
    plans = bank.plans(images)
    jobs = []
    base = 0
    shift = tuple(shift or (0,)*len(c.rules))
    for k, offer in enumerate(offers):
        base -= min(0, *shift)
        tag = 65537+k
        if wrong is None:
            require(recovery and (c.sync or not any(shift)), "Missing prediction for a timing control")
            w = check(c, offer, shift=shift)
        else:
            w = ticks(c, offer, recovery=recovery, shift=shift)
            require(w.logical == wrong != evaluate(c, offer), "Lost failure")
        jobs.append((offer, tag, base, w, recovery))
        base = script(plans, c, offer, base, tag, shift)
    wire = tuple(bank.Tap(i, 0) for i in range(len(images)))
    traces, replies, report = bank.execute(runner, name, images, ((wire, ()),)*len(images), plans, base)
    for i, trace in enumerate(traces):
        require(trace.stops() == [j[2]+j[3].stopped[i] for j in jobs], "Unexpected stop")
        drives = trace.column(16, True)
        require(all(not any(drives[j[2]+min(0, *shift):j[2]]) for j in jobs), "Premature drive")
    cases = [inspect(traces, replies, c, *job) for job in jobs]
    report.update(cases=cases, circuit=asdict(c), recovery=recovery, shift=shift, counts=c.counts)
    return report


def cascade(runner, name, chain, offers, **opts):
    for offer in offers:
        require(chain.answer(offer) == evaluate(chain.circuit, offer), "Matrix specification")
    return run(runner, name, chain.circuit, offers, **opts)


def rules(runner):
    # AND and NAND, OR, XOR = NAND && OR, then select one of two fresh TX rows.
    mux = Circuit(13, (
        Rule((0, 1), (3,)), Rule((0, 1), (4,), invert=True),
        Rule((0,), (5,)), Rule((1,), (5,)), Rule((4, 5), (7,)),
        Rule((7,), (10, 11, 12), live=True),
        Rule((7,), (10, 11, 12), live=True, invert=True)))
    inputs = [Offer(f"{j:02b}"+"0"*11, (f"{j:03b}", f"{7-j:03b}")) for j in range(4)]
    for offer in inputs:
        value = evaluate(mux, offer)
        same = offer.request[0] == offer.request[1]
        require(value[7] == str(int(not same)) and value[10:] == offer.rows[int(same)], "Selector")
    path = Chain((2, 3, 2, 1))
    layers = (("101", "010"), ("10", "01", "00"), ("1", "0"))
    queries = [path.offer(x, layers) for x in ("10", "01", "11", "00")]
    queries.append(path.offer("01", (("010", "100"), ("11", "00", "11"), ("0", "1"))))
    coverage = Chain((2, 3), 5, True)
    jobs = [coverage.offer(x, [("101", "011")], y) for x in ("00", "01", "10", "11")
            for y in ("111", "001")]
    return [
        run(runner, "multiplex", mux, inputs),
        cascade(runner, "path", path, queries),
        cascade(runner, "cover", coverage, jobs, shift=(-458, 5, -716)),
    ]


def panel():
    """31 independent suppliers. The last one is a spare for all 30 requirements."""
    c = Chain((31, 30), 5, True)
    diagonal = tuple(f"{1 << i:030b}" for i in range(30))
    asks = "1"*30
    selected = asks+"0"
    missing = "1"*11+"0"+"1"*18+"0"
    base = (*diagonal, asks)
    cases = [
        c.offer(selected, [base], asks),
        c.offer(missing, [base], asks),
        c.offer(missing, [base], f"{(1 << 30)-1-(1 << 11):030b}"),
        c.offer(missing, [(*diagonal[:4], asks, *diagonal[5:], "0"*30)], asks),
    ]
    return c, cases


def rules_large(runner):
    c, offers = panel()
    require([c.answer(o)[-1] for o in offers] == list("1011"), "Unexpected coverage")
    return [cascade(runner, "suppliers", c, offers, shift=tuple(5-9*i for i in range(32)))]


def cold_control(runner):
    """First boot leaves D high. A listener waiting only for high starts early."""
    c = Circuit(4, (Rule((0,), (3,), live=True),), sync=False)
    master = lower([Instruction("pulse", Cell()), transmit(4, True), HALT], idle_enabled=1)
    listener = lower([wait(Guard(1, 1)), *hold(246), wait(LOW), *hold(7), transmit(4), HALT])
    images = (master, listener)
    offer = Offer("1000", ("1",))
    plans = bank.plans(images)
    wire = (bank.Tap(0, 0), bank.Tap(1, 0))
    end = 0
    for tag in (65537, 65538):
        end = script(plans, c, offer, end+500, tag, (-500,))
    (master, row), (reads, sends), report = bank.execute(
        runner, "cold-start", images, ((wire, ()),)*2, plans, end)
    cases = []
    drives = row.column(16, True)
    for i, base in enumerate((500, 500+end//2)):
        tag = 65537+i
        rx = bank.receipt([r for r in reads if r.tag == tag], tag, 5, 5)
        bank.receipt([r for r in sends if r.tag == tag], tag, 1)
        emit = (103, 352)[i]
        actual = [t-base for t in range(base-500, base+c.length) if drives[t]]
        require(actual == [emit, emit+1, emit+2] and row.stops()[i]-base == emit+3,
                f"Bad early arm prediction {actual} {row.stops()}")
        require(master.stops()[i]-base == 357 and rx == ("00111", "00110")[i], "Cold discrepancy")
        cases.append(dict(rx=rx, emit=emit, base=base, tag=tag))
    report.update(cases=cases, shift=(-500,), offer=asdict(offer))
    return report


def rule_controls(runner):
    c = Chain((2, 3), 5, True)
    raw = replace(c.circuit, sync=False)
    rows = [("101", "011")]
    return [
        cold_control(runner),
        run(runner, "late-start", raw, [c.offer("11", rows, "111")],
            shift=(1, 0, 0), wrong="1101100"),
        run(runner, "no-recovery", raw, [c.offer("00", rows, "100")],
            recovery=False, wrong="0001111"),
    ]
