"""Simultaneous ranked replies. Keep the same images across queries."""
from dataclasses import asdict, replace

from streaming_transport import Opcode
from streaming_wire_cases import require

from . import bank
from .bank import Tap
from .ranking import Contest, Timing, expected, images, ranking, source_mask, ticks

START = 338  # First TX body, measured from the START request's first pin frame.


def wiring(r, timing):
    q = (Tap(0, 0),)
    members = range(1+r, 1+2*r)
    x = q + tuple(Tap(i, 0, timing.delay) for i in members)
    d = tuple(Tap(i, 1, timing.data_delay) for i in members)
    s = tuple(Tap(i, 2) for i in members) + (Tap(1+2*r, 2),)
    return ((((), ()),)*(1+r) + tuple((x, (Tap(i, 0),)) for i in range(1, 1+r))
            + ((x, (Tap(0, 1),)), (d, s)))


def script(plans, c, timing, base, tag, span, early_release):
    tx = (c.query, *c.keys)
    rx = c.width*c.take
    bank.launch(plans, [*map(len, tx), *c.counts, rx], base)
    for plan, word in zip(plans[:len(tx)], tx, strict=True):
        bank.supply(plan, tag, base, word, timing.period*c.scale)
    if early_release:
        plans[len(tx)].add(base+245, Opcode.RELEASE, tag=tag)
    for p in plans[:-1]:
        bank.close(p, tag, base+START+span)
    bank.close(plans[-1], tag, base+START+span, rx)
    return max(p.end for p in plans)


def inspect(traces, logs, c, timing, ref, base, tag, wrong):
    start, r, b = base+START, len(c.keys), c.width
    last, samples, logical = expected(c, timing)
    hits = [row[-1] for row in ref.hits]
    if wrong is None:
        require((hits, ref.samples, ref.data) == (last, samples, logical), "Closed-form prediction")
    else:
        require(logical != wrong == ref.data, "Missing the predicted failure")

    def measured(i, field, before=False):
        return traces[i].column(field, before)[start:start+ref.length]

    def stopped(i, t):
        ends = [x-base for x in traces[i].stops() if base <= x < start+ref.length]
        require(ends == [START+t], f"Chip {i}: stop {ends} expected {START+t}")

    def issued(i):
        return [q for q in logs[i] if q.tag == tag]

    period = timing.period*c.scale
    for i, word in enumerate((c.query, *c.keys)):
        enables = bytes(source_mask(word, t, period, 0 if i else 2) for t in range(ref.length))
        require(measured(i, 16, True) == enables, f"Sender {i} waveform")
        stopped(i, period*len(word)-1)
        bank.receipt(issued(i), tag, tx=len(word))
    for i, wire in enumerate(ref.wires, 1+r):
        require(measured(i, 19) == wire, f"Chip {i} sampled inputs")
    for j, row in enumerate(ref.counters):
        i = 1+r+j
        require(measured(i, 16, True) == row, f"Chip {i} enables")
        stopped(i, hits[j]+4+(4*b if j < r else 0))
        bank.receipt(issued(i), tag)
    stopped(-1, ref.samples[-1]+4)
    answer = bank.receipt(issued(-1), tag, rx=c.take*b)
    require(answer == ref.data.translate(str.maketrans("01", "10")), "Reader reply")
    return dict(contest=asdict(c), base=base, tag=tag, counts=c.counts, last_hits=hits,
                samples=ref.samples, data=ref.data, expected=logical, rx=answer,
                groups=list(map(asdict, ranking(c))), control=wrong is not None)


def run(runner, name, cases, timing=Timing(), wrong=None, *, early_release=False):
    im = images(cases[0], timing)
    plans = bank.plans(im)
    jobs = []
    end = 0
    for i, c in enumerate(cases):
        require(images(c, timing) == im, "Image changed")
        ref = ticks(c, timing)
        tag = 65537+i
        jobs.append((c, timing, ref, end, tag, wrong))
        end = script(plans, c, timing, end, tag, ref.length, early_release)
    wires = wiring(len(cases[0].keys), timing)
    first = 1+len(cases[0].keys)
    refused = [(first, 1)] if early_release else []
    ports, replies, report = bank.execute(runner, name, im, wires, plans, end, refused=refused)
    if early_release:
        retry = replies[first].pop(1)
        require(len(jobs) == 1 and retry.busy and retry.valid and retry.tag == tag and
                not retry.fault, "Unexpected reason for refusal")
        report["premature_release"] = f"{retry.packet:052x}"
    rows = [inspect(ports, replies, *job) for job in jobs]
    report.update(cases=rows, timing=asdict(timing))
    return report


def panel():
    return Contest("1111", ("0000", "1011", "0011", "1111"),
                   ("1000", "0100", "0010", "0001"), 4)


def rank(runner):
    c = panel()
    q = Contest("01101", ("00000", "11111", "00101", "00111"),
                ("110", "011", "100", "010"), 4, True)
    return [
        run(runner, "order", [c, replace(c, query="0000"),
            replace(c, query="1", keys=("1", "0", "0", "1")),
            replace(c, take=1, query="1000", costs=(0, 1, 0, 1), max_cost=1)]),
        run(runner, "distance", [q, replace(q, costs=(0, 1, 3, 0), max_cost=3),
            replace(q, query="01010", keys=("10101",)*4)]),
        run(runner, "margin", [c], Timing(period=6, delay=1, data_delay=2)),
    ]


def rank_controls(runner):
    early = "0011" "0001" "0100" "0000"
    c = panel()
    results = [run(runner, "rank-"+name, [c], t, answer) for name, t, answer in [
        ("fetch", Timing(early=False), early),
        ("delay", Timing(delay=1), early),
        ("free", Timing(early=False, hold=False), "0011" "1000" "0000" "0000"),
        ("late", Timing(data_delay=3), "0000" "0010" "0001" "0100")]]
    return results + [run(runner, "refused", [c], early_release=True)]


def walsh(i):
    """Odd positive indices own the one label. Entries are parity bits."""
    return "".join(str((i & j).bit_count() % 2) for j in range(256))


def vote():
    keys = tuple(map(walsh, range(1, 65)))
    a, b = keys[8], keys[27]
    q = "".join(str(int(x == y == "1")) for x, y in zip(a, b, strict=True))
    k = next(i for i in range(256) if a[i] == "0" and b[i] == "1")
    c = Contest(q, keys, ("1", "0")*32, 1)
    return [c, replace(c, query=q[:k]+"1"+q[k+1:])]


def rank_large(runner):
    """Ask for a full partition, then the top label of a much larger panel."""
    keys = tuple(walsh(i)+str(i%2) for i in range(1, 9))
    labels = tuple(format(128 >> i, "08b") for i in range(8))
    c = Contest("11001"*51+"10", keys, labels, 8)
    long = run(runner, "long", [c, replace(c, query="1"*257, costs=tuple(range(8)), max_cost=7)])
    big = run(runner, "vote", vote())
    return [long, big]
