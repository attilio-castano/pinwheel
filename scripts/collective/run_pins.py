"""Public-pin trials of the sliding-window chain, with failure controls."""
from streaming_wire_cases import require

from . import bank
from .bank import Tap
from .counting import BOOT, width
from .runs import common, credits, decode, origin, sender, stage, statistics, tail, trace


def wiring(r, depth, late):
    line = tuple(Tap(i, j) for i in range(r) for j in (0, 1))
    return [((), ())]*r+[(line, () if i == 0 else (Tap(r+i-1, 0, late),)) for i in range(depth)]


def script(plans, rows, depth, options, start, tag):
    r, k = len(rows), width(rows)
    budget = credits(k, depth)
    append = options.get("pad", True)
    for i, p in enumerate(plans):
        if i < r:
            word = rows[i]+"0"*append
            bank.launch([p], [len(word)], start)
            bank.supply(p, tag, start, word, 4)
            bank.close(p, tag, start+tail(k))
        else:
            offset = options.get("start", 128)
            bank.launch([p], [budget[i-r]-options.get("subtract", 0)], start+offset)
            bank.close(p, tag, start+origin(k)+1+depth*options.get("late", 0))
    return max(p.end for p in plans)


def inspect(traces, logs, rows, depth, options, start, tag, finish, wrong):
    k, r = width(rows), len(rows)
    joint = common(rows)
    reference = statistics(joint, depth)
    raw, drives, stopped = trace(joint, depth, **options)
    tail0 = tail(k) if options.get("pad", True) else tail(k)-4
    for i, (tr, log) in enumerate(zip(traces, logs, strict=True)):
        stops = [t-start for t in tr.stops() if start <= t < finish]
        expected = [tail0-1 if i < r else stopped[i-r]]
        require(stops == expected, f"Chip {i} clocks {stops} expected {expected}")
        bank.receipt([q for q in log if q.tag == tag], tag, k+options.get("pad", True) if i < r else 0)
        if i >= r:
            seen = tr.column(19)[start:start+len(raw)]
            drive = tr.column(16, True)[start:start+len(raw)]
            require(bytes(x & 1 for x in seen) == raw, "Joint data shape")
            require(drive == drives[i-r], f"Pulse timing on stage {i-r}")
    if wrong is None:
        require(not options and decode(stopped, k) == reference, "Wrong window counts")
    else:
        require(wrong == stopped and wrong != tuple(origin(k)-4*n for n in reference),
                "Missing timing failure")
    return dict(rows=rows, reference=reference, origin=origin(k), stopped=stopped, tag=tag,
                start=start, elapsed=finish-start)


def run(runner, name, cases, depth, *, wrong=None, **options):
    r = len(cases[0])
    images = [sender()]*r+[stage()]*depth
    plans = bank.plans(images)
    jobs, base = [], 0
    for j, rows in enumerate(cases):
        require(len(rows) == r, "Owner count changed")
        tag = 65537+j
        end = script(plans, rows, depth, options, base, tag)
        jobs.append((rows, depth, options, base, tag, end, wrong))
        base = end
    traces, replies, report = bank.execute(runner, name, images, wiring(
        r, depth, options.get("late", 0)), plans, base)
    results = [inspect(traces, replies, *job) for job in jobs]
    report.update(cases=results, wall=BOOT+base, depth=depth, options=options,
                  commands=sum(3+len(log) for log in replies))
    return report


SHORT = ("1110111", "1111101")


def runs(runner):
    cases = [SHORT, ("1110111", "1111111"), ("0"*7, "1"*7), ("1"*7, "1"*7),
             ("1010101", "1010101")]
    return [run(runner, "runs-five", cases, 5),
            run(runner, "runs-one", [("1",), ("0",)], 1)]


def run_controls(runner):
    return [run(runner, "runs-late", [SHORT], 5, late=1, wrong=(382, 395, 404, 405, 406)),
            run(runner, "runs-no-pad", [SHORT], 5, pad=False, wrong=(379, 387, 391, 395, 395)),
            run(runner, "runs-start", [SHORT], 5, start=249, wrong=(386, 398, 402, 402, 402)),
            run(runner, "runs-credit", [SHORT], 5, subtract=1, wrong=(378, 390, 394, 398, 398))]


def run_large(runner):
    """One long run vs two shorter ones. Change one owner's bits only."""
    k, n = 704, 10
    # The other nine owners veto disjoint sets of early slots.
    donors = tuple("".join("0" if j < k-17 and j % (n-1) == i else "1"
                           for j in range(k)) for i in range(n-1))
    a = "1"*(k-17)+"0"+"1"*16
    b = "1"*(k-17)+"1"*8+"0"+"1"*8
    return [run(runner, "runs-long", [(*donors, a), (*donors, b)], 16)]
