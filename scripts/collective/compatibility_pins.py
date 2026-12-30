"""Full public sessions of the simultaneous veto, including expected errors."""
from dataclasses import asdict

from streaming_wire_cases import require

from . import bank
from .bank import Tap
from .compatibility import BODY, Profile, Timing, check, ticks


def wiring(r, times):
    shared = tuple(Tap(i, 0) for i in [*range(0, 2*r, 2), *range(2*r, 3*r)])

    def private(i):
        need = (Tap(2*i+1, 0),)
        return need+(Tap(2*i, 1), Tap(2*i+1, 1)) if times.window else need

    return ((shared, ()), ((), ()))*r + tuple((shared, private(i)) for i in range(r))


def script(plans, c, base, tag, times, phases):
    n, r = c.width+2, len(c.items)
    words = c.tx()
    for i, plan in enumerate(plans):
        start = base+phases[i//2 if i < 2*r else i-2*r]
        bank.launch([plan], [n if i < 2*r else 1], start)
        if i < 2*r:
            bank.supply(plan, tag, start, words[i], times.period)
            rx = n if i%2 == 0 else 0
            bank.close(plan, tag, start+BODY+times.period*n, rx, offset=rx)
        else:
            bank.close(plan, tag, base+times.deadline(c.width))
    return max(p.end for p in plans)


def inspect(pts, logs, c, base, tag, times, phases, w, stop):
    r, n = len(c.items), c.width+2
    for i, (pt, log) in enumerate(zip(pts, logs, strict=True)):
        end = base+times.deadline(c.width)
        a = pt.column(16, True)[base:end]
        if a != w.drives[i]:
            t = next(j for j, (x, y) in enumerate(zip(a, w.drives[i], strict=True)) if x != y)
            raise RuntimeError(f"Chip {i} at pre-edge {t}: drive {a[t]}, expected {w.drives[i][t]}")
        require(pt.column(19)[base:end] == w.raw[i], f"Chip {i} sampled input")
        stopped = [x-base for x in pt.stops() if base <= x < stop]
        require(stopped == [w.stopped[i]], f"Chip {i} stop {stopped}, expected {w.stopped[i]}")
        rd = i < 2*r and i%2 == 0
        answer = bank.receipt([x for x in log if x.tag == tag], tag, n if i < 2*r else 0, n if rd else 0)
        if rd:
            require(answer == w.reads[i//2], f"Chip {i}: expected {w.reads[i//2]}, read {answer}")
    return dict(items=c.items, base=base, tag=tag, phases=phases, rx=w.reads, expected=c.answer(),
                slots=c.transcript(), hits=w.hits, stopped=w.stopped, elapsed=stop-base)


def run(runner, name, cases, times=Timing(), *, wrong=None):
    r = len(cases[0][0].items)
    images = times.images(r)
    plans = bank.plans(images)
    jobs = []
    base = 0
    for i, (c, phases) in enumerate(cases):
        tag = 65537+i
        require(len(c.items) == r == len(phases), "Changed the participants")
        if wrong is None:
            w = check(c, times, phases)
        else:
            w = ticks(c, times, phases)
            answers = "".join(x[-1] for x in w.reads)
            require(wrong == answers != str(int(c.answer()))*r, "Missing predicted failure")
        stop = script(plans, c, base, tag, times, phases)
        jobs.append((c, base, tag, times, phases, w, stop))
        base = stop
    traces, replies, report = bank.execute(runner, name, images, wiring(r, times), plans, base)
    results = [inspect(traces, replies, *job) for job in jobs]
    report.update(cases=results, timing=asdict(times))
    return report


def compatibility(runner):
    cases = [("1", "1"), ("2", "0"), ("0", "2"), ("0", "0"),
             ("101", "112"), ("112", "101"), ("220", "011"), ("220", "012"),
             ("0"*62, "1"*62), ("2"*62, "0"*62)]
    return [run(runner, "veto", [(Profile(v), (0, 0)) for v in cases])]


def compatibility_skew(runner):
    results = []
    for p in (4, 6, 8):
        times = Timing(p, True)
        phases = (0, times.center)
        good = [(Profile(v), phases) for v in (
            ("0", "2"), ("2", "0"), ("1", "0"), ("0", "1"),
            ("2"*61+"1", "0"*62), ("0"*62, "2"*62), ("1"*62, "0"*62))]
        results.append(run(runner, "window-"+str(p), good, times))
        outside = [(Profile(("0", "2")), (0, times.center+1))]
        results.append(run(runner, "outside-"+str(p), outside, times, wrong="00"))
    return results


def compatibility_controls(runner):
    return [
        run(runner, "boundary", [(Profile(("2", "0")), (0, 1))], wrong="10"),
        run(runner, "no-marker", [(Profile(("1", "0")), (0, 1))],
            Timing(window=True, marker=False), wrong="10"),
        run(runner, "short-veto", [(Profile(("00000", "11111")), (0, 0))],
            Timing(duration=13), wrong="11"),
    ]


def large():
    """Change only the last need bit. D is identical until the answer slot."""
    roles = tuple("".join("1" if j%32 == 31 else "2" if j%32 == i else "0"
                          for j in range(2, 64)) for i in range(31))
    veto = (*roles[:-1], roles[-1][:-1]+"0")
    require(Profile(roles).answer() and not Profile(veto).answer(), "Missing decision change")
    return [Profile(roles), Profile(veto)]


def compatibility_large(runner):
    result = run(runner, "veto-large", [(c, (0,)*31) for c in large()])
    yes, no = result["cases"]
    require(yes["slots"][:-1] == no["slots"][:-1] and yes["slots"][-1] != no["slots"][-1],
            "Need must be invisible until the answer")
    require(len(set(yes["rx"])) == len(set(no["rx"])) == 1 and
            yes["rx"][0][:-1] == no["rx"][0][:-1], "Mismatch before final RX")
    return [result]
