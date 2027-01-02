"""Ask several independent order statistics of the same offer stream.

The return net goes to listeners instead of feeding another veto. A listener's
START count chooses the rank. A count of N+1 returns the population total.
All variable results use public BUSY times and ordinary RX exports only.
"""
from random import Random

from streaming_wire_cases import require

from . import guard_array, option_pins, options, queries, skew_pins as board
from .programs import binary
from .skew_pins import CLEAR, STEP, T


def unroll(p):
    """One veto per conflict, with no latch. The final blank supplies a clock."""
    history = []
    seen = False
    for j in range(p.n):
        row = p.cells(j)
        yes = tuple(options.grants(cell, a) for a in (0, 1) for cell in row)
        supported = tuple(yes[b] or yes[p.k+b] for b in range(p.k))
        veto = tuple(not good and options.WAIVE not in cell
                     for good, cell in zip(supported, row, strict=True))
        history.append((seen, yes, supported, veto))
        seen = not any(veto)
    history.append((seen, (False,)*(2*p.k), (False,)*p.k, (False,)*p.k))
    require(tuple(j-1 for j, (on, *_) in enumerate(history) if on) == p.answers(),
            "Mismatch between vetoes and feasible windows")
    return tuple(history)


def decode(n, q, fall):
    """Decode (index, 0) or (None, exact shortfall) from a boot-relative BUSY fall."""
    require(type(q) is int and 1 <= q <= n+1, "Invalid rank")
    end = T+STEP*n
    if fall < end+17:
        j, slack = divmod(fall-(T+STEP+4), STEP)
        require(q-1 <= j < n and slack <= 1, "Impossible data time")
        return j, 0
    i, slack = divmod(fall-(end+17), CLEAR)
    require(i < q and slack <= 1, "Impossible deficit time")
    return None, i+1


def choice(k, u, owners, j, replies):
    """Use only the listener time and that owner's duplex results."""
    return binary(replies[k*(owners+u)+b][j] == "0" for b in range(k))


def apertures(p, history, quotas):
    """The first 3k guards count through the whole stream. Listeners can stop early."""
    end = board.times(p)[0]
    fixed = board.windows(p, history)
    for _ in range(3*p.k):
        yield next(fixed)
    success = [T+STEP*j for j, (good, *_) in enumerate(history) if good]
    for q in quotas:
        yield success[:q]+[end+13+CLEAR*i for i in range(max(0, q-len(success)))]


def validate(p, rx, quotas, events, stops, replies):
    history = unroll(p)
    require(tuple(board.expected(p, rx, history)) == replies, "Incorrect second votes")
    jitter = []
    for want, actual in zip(apertures(p, history, quotas), events, strict=True):
        jitter.extend(i-j for i, j in zip(actual, want, strict=True))
    require(all(d in (0, 1) for d in jitter), "Early, extra or late contact")
    answers = p.answers()
    for i, q in enumerate(quotas, len(rx)+3*p.k):
        got = decode(p.n, q, stops[i])
        expected = (answers[q-1], 0) if q <= len(answers) else (None, q-len(answers))
        require(got == expected, "Ordinal or deficit")
    return jitter.count(0), jitter.count(1)


def reply_time(p, hosts, j):
    """The full reply containing RX index j has left every owner's host port."""
    return max(t+size for h in hosts[p.lanes:2*p.lanes] for t, _, size in [h.frames[2+j//32]])


def readout(p, hosts, quotas, first, result, *, wrong):
    boot = max(result["boot"])
    cutoff = T+STEP*p.n+5
    for i, q in enumerate(quotas, first):
        fall = result["stops"][i]
        j, deficit = decode(p.n, q, fall)
        ready = fall
        word = None
        if j is not None:
            votes = {choice(p.k, u, p.owners, j, result["live"]) for u in range(p.owners)}
            require(len(votes) == 1, "Different owner choices")
            word = votes.pop()
            require(wrong or p.check(j, word), "Invalid common assignment")
            ready = max(fall, reply_time(p, hosts, j))
        yield dict(q=q, index=j, short=deficit, assignment=word, fall=boot+fall,
                   decision=boot+min(fall, cutoff), ready=boot+ready)


def trial(runner, name, p, quotas, kind):
    rx = board.readers(p)
    wires, nets = board.layout(p, rx, board.lag(kind), quotas=quotas)
    ports, hosts = board.program(p, rx, quotas=quotas)
    length = max(h.end for h in hosts)
    waves, events, stops, replies = board.predicted(p, rx, wires, length, quotas=quotas)
    wrong = kind == "beyond"
    jitter = None if wrong else validate(p, rx, quotas, events, stops, replies)
    packets = option_pins.words(p, rx)
    out = guard_array.check(runner, name, ports, wires, hosts, board.phases(rx), STEP, p.n+1,
                            waves, stops, replies, send_counts=tuple(map(len, packets)))
    first = len(rx)+3*p.k
    observed = list(readout(p, hosts, quotas, first, out, wrong=wrong))
    paths = [d.delay for pair in wires for line in pair for d in line]
    boot = max(out["boot"])
    service = sum(size for h in hosts for _, _, size in h.frames) + sum(t-1 for t in out["boot"])
    out.update(k=p.k, n=p.n, owners=p.owners, nets=nets, tx=len(rx), tx_bits=sum(map(len, packets)),
               delay=kind, paths=[paths.count(j) for j in range(3)], contacts=jitter, events=events,
               observed=observed, expected=p.answers(), latest_vote=boot+reply_time(p, hosts, p.n-1),
               last_data=boot+reply_time(p, hosts, p.n), service=service, listener=first)
    return out


def control():
    """Losing the first good event changes the assignment returned for rank one."""
    return options.Program((((1,), (2,)), ((1,), (2,))))


def stat_controls(runner):
    p = control()
    cases = [trial(runner, "stat-"+kind, p, (1, 2, 3), kind)
             for kind in ("early", "late", "edge", "beyond")]
    good, wrong = cases[-2:]
    require(wrong["paths"][2] == 1 and wrong["packets"] == good["packets"],
            "Over-budget control should change one delay without changing replies")
    require([(u["index"], u["short"]) for u in wrong["observed"]] ==
            [(1, 0), (None, 1), (None, 2)], "Different control failure")
    return cases


def stat_small(runner):
    rows = (options.singleton(options.WAIVE, 0), options.singleton(1, 2),
            options.singleton(1, 3, 2), options.singleton(3, 3))
    return [trial(runner, f"stat-case-{i}", p, (1, 2), 833+i) for i, p in enumerate(rows)]


def example(k, early=True, last=True):
    """Traces differ by a private first-option grant. Each owner accepts every row."""
    require(k in (8, 12), "Fixture width")
    n = 512
    q = queries.hardest(n, k)
    rng = Random(11258+k)
    compatible = ((1, 1), (2, 3), (3, 3), (3, 1), (1, 3), (2, 2), (-1, 2), (3, -1))
    fixed = {31+5*i for i in range(q-2)} | {options.TARGET}
    data = [[], []]
    for j in range(n):
        row = [rng.choice(compatible) for _ in range(k)]
        if j not in fixed:
            if j in (options.EARLY, n-1):
                change = early if j == options.EARLY else last
                row[rng.randrange(k)] = (3 if change else 2, 1)
            else:
                for b in rng.sample(range(k), rng.randint(1, 5)):
                    row[b] = rng.choice(((1, 2), (2, 1)))
        for i, part in enumerate(zip(*row, strict=True)):
            data[i].append(part)
    return options.Program(tuple(map(tuple, data)))


def stat_plans(runner):
    panels = [example(8, a, b) for a, b in ((False, False), (False, True), (True, True))]
    q = queries.hardest(512, 8)
    ranks = (1, 28, q, 513)
    cases = [trial(runner, "stat-"+name, p, ranks, 7001)
             for name, p in zip(("miss", "last", "prior"), panels, strict=True)]
    for a, b in zip(cases, cases[1:]):
        require(all(a[key] == b[key] for key in ("programs", "live", "packets", "paths", "wall")),
                "Different query replies")
    require([(u["observed"][2]["index"], u["observed"][2]["short"]) for u in cases] ==
            [(None, 1), (511, 0), (347, 0)], "Missed quota boundary")
    return cases


def stat_large(runner):
    """Same inputs, programs and wires. Change only one START count."""
    p = example(12)
    q = queries.hardest(p.n, p.k)
    cases = [trial(runner, f"stat-large-{rank}", p, (rank,), 8981) for rank in (q, p.n+1)]
    a, b = cases
    require(all(a[key] == b[key] for key in ("programs", "live", "packets", "paths", "wall")),
            "Different installations or replies")
    require(a["observed"][0]["index"] == options.TARGET and
            b["observed"][0]["short"] == p.n-q, "Different rank or total")
    return cases
