"""Two-rate packet realization of Duplex.physical.

Four families of fast TX sources drive private Y, offer strobe S,
bus markers and measurement strobe X. At the guard rate, each pair of
guards has contacts (Y,S), (Y,B). The sum meter has (B,X). A final RX
reads a table TX when the meter HALTs. Compare every sampled contact.
"""

from itertools import product

from streaming_wire_cases import require

from . import bank, cadence
from .agreements import Edge, Offers, path
from .arbitration import PERIOD
from .arbitration_pins import combine, paired
from .arbitration_raw import send
from .cancellation import Problem, challenge, tree
from .duplex import Action, duel, parity, rest
from .duplex_install import ORIGIN, install
from .duplex_raw import motion, simulate
from .final_pins import match
from .lanes import TAG


def exercise(runner, name, c, r, *, y_delay=0, x_delay=0, marker_lag=0, table_lag=0):
    """The release deadlines depend only on tape dimensions. Delay units as in simulate."""
    fixed = install(c, y_delay=y_delay, x_delay=x_delay, marker_lag=marker_lag, table_lag=table_lag)
    q, n, t = c.teams, c.active, c.period
    periods, release = fixed.periods, fixed.release
    traces, replies, report = bank.execute(runner, "duplex-"+name, fixed.images, fixed.wires,
                                           fixed.plans, fixed.length, joined=True, periods=periods)
    require(report["edges"] == fixed.budget()["edges"], "Unexpected replay size")
    date, stops = inspect(fixed, r, traces, replies)

    slots = tuple(c.run())
    report.update(teams=q, active=n, origin=ORIGIN, periods=periods,
                  shift=[y_delay, x_delay, marker_lag, table_lag], release=release,
                  sample=date, stops=stops, answer=r.answer, policy=c.table,
                  select=c.select, intended=c.total(slots),
                  bus=list(r.bus[:t]), votes=[s.answer for s in slots],
                  dates=r.dates, hits=r.hits, frames=fixed.frames, **fixed.price())
    return report


def inspect(fixed, r, traces, replies):
    """Compare the installed ports at a common local origin, including drain."""
    c = fixed.tape
    q, n = c.teams, c.active
    words, times = fixed.words, fixed.times
    base, meter = len(words), len(fixed.images)-3
    gates = {q, q+2}
    at, release = fixed.table_start, fixed.release
    date = ORIGIN+r.sample
    stops = [s+4*len(w)-1 for s, w in zip(times, words, strict=True)]
    stops += [ORIGIN+d[k] for k in (0, 1) for d in r.dates]
    stops += [ORIGIN+r.hits[-1]+4, at+4*len(c.table)-1, date+4]
    for i, (tr, log, stop) in enumerate(zip(traces, replies, stops, strict=True)):
        require(tr.stops() == [stop], f"Port {i} stops {tr.stops()} vs {stop}")
        require(not any(reply.fault for reply in log), f"Fault on {i}")
        pins = tr.column(16, True)
        raw = tr.column(19)
        if i < base:
            bank.receipt(log, TAG, tx=len(words[i]))
            tail = bytes([int(i not in gates)])*(tr.length-stop-1)
            match(i, "TX", pins[times[i]:], motion(words[i], i in gates)+tail)
        elif i < meter:
            bank.receipt(log, TAG)
            pos = (i-base) % q
            y = bytes(x | z for x, z in zip(r.private[pos], r.detector[pos], strict=True))
            if i < base+q:
                wave, other = r.relay[pos], r.strobe
            else:
                wave, other = r.detector[pos], r.bus
            match(i, "guard", pins[ORIGIN:release], wave)
            match(i, "contacts", raw[ORIGIN:release], combine(y, other))
        elif i == meter:
            bank.receipt(log, TAG)
            match(i, "meter", pins[ORIGIN:release], cadence.Meter(1, n+1, 1).enables(c.close, r.hits))
            match(i, "meter contacts", raw[ORIGIN:release], combine(r.bus, r.select))
        elif i == meter+1:
            bank.receipt(log, TAG, tx=len(c.table))
            match(i, "table", pins[at:stop+1], send(c.table, 1, 2))
        else:
            rx = bank.receipt(log, TAG, rx=1)
            hit = next(j for j in range(ORIGIN+3, release) if not raw[j] & 2)
            require(hit == date and rx == str(raw[hit] & 1) == str(r.answer), "Policy mismatch")
    return date, stops


def run(runner, label, tape, *, wrong=False, **kw):
    r = simulate(tape, **kw)
    slots = tuple(tape.run())
    want = int(tape.table[tape.total(slots)])
    require((r.answer != want) == wrong, "Unexpected exported result")
    if not wrong:
        r.check(tape, kw.get("marker_lag", 0))
    report = exercise(runner, label, tape, r, **kw)
    report.update(wrong=wrong, expected=want)
    return report


def matching(runner, label, offers):
    t = offers.tape()
    r = simulate(t)
    matches, chosen = offers.check(t, r)
    report = exercise(runner, label, t, r)
    report.update(start=offers.start, matches=matches, chosen=chosen)
    return report


def duplex_small(runner):
    seq = []
    for a, b in product(range(2), repeat=2):
        seq.append(run(runner, f"pair-{a}-{b}", parity(2, (duel(a, b << 1),))))
    ops = (duel(1, 2), rest(3), Action(0, 4, 0, 0, 2), rest(1), duel(2, 4))
    seq.append(run(runner, "memory", parity(3, ops)))
    offers = Offers(4, (Edge(0, 1, True, False), Edge(1, 2), Edge(0, 1), Edge(3, 0)), 15)
    seq.append(matching(runner, "willing", offers))
    return seq


def duplex_path(runner):
    pair = [matching(runner, f"path-64-{j}", path(64, j)) for j in range(2)]
    paired(*pair, 0, 1 << 61)
    require([len(x["matches"]) for x in pair] == [31, 32] and
            all(i != j for i, j in zip(pair[0]["chosen"], pair[1]["chosen"], strict=True)),
            "Wrong alternating path")
    return pair

def duplex_controls(runner):
    t = parity(2, (duel(1, 0),))
    seq = [run(runner, f"delay-{m}-{v}", t, marker_lag=m, table_lag=v)
           for m, v in product(range(2), repeat=2)]
    seq += [run(runner, "boundary", t, marker_lag=2, wrong=True),
            run(runner, "late-x", t, x_delay=2, wrong=True),
            run(runner, "late-y", parity(2, (duel(1, 2),)), y_delay=2, wrong=True)]
    pair = [run(runner, f"keep-{j}", parity(3, (duel(1, 2), rest(3), rest(j), duel(2, 4))))
            for j in (3, 2)]
    paired(*pair, 4, 1 << (63-14))
    require([p["intended"] for p in pair] == [1, 2], "Wrong selective release")
    return seq+pair


def witness(runner, label, case):
    t = case.packet()
    r = simulate(t)
    r.check(t)
    limit = t.clear+PERIOD*t.active+4
    free = sum(1 << i for i, (_, stop) in enumerate(r.dates) if stop == limit)
    require(free == tuple(t.run())[-2].left, "Wrong private witness")
    report = exercise(runner, label, t, r)
    report.update(start=case.inputs, witness=free)
    return report


def duplex_witness(runner):
    # The same two-bit weight can leave different owners. Equalize packet lengths.
    jobs = (tree(4)+(rest(3),), (duel(1, 2), duel(1, 4), duel(2, 8), duel(5, 10)))
    pair = [witness(runner, f"identity-{i}", Problem(4, p, 13)) for i, p in enumerate(jobs)]
    require([r["witness"] for r in pair] == [1, 8] and pair[0]["answer"] == pair[1]["answer"] and
            pair[0]["sample"] == pair[1]["sample"], "Wrong triple identity")
    return pair


def duplex_orders(runner):
    runs = []
    for name, word in (("tree", tree(16)), ("chain", challenge(16)[0])):
        pair = [witness(runner, f"{name}-{j}", Problem(16, word, 65534+j)) for j in range(2)]
        paired(*pair, 0, 1 << 61)
        require([r["intended"] for r in pair] == [7, 8], "Bad count")
        runs.extend(pair)
    return runs
