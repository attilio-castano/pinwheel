"""Predict public pins from the six-bit address, then match all of them."""
from streaming_transport import Opcode
from streaming_wire_cases import require

from . import bank, fold, parallel
from .final_pins import match
from .flow_date_demos import paired
from .quiet_pins import interval, levels, start


def forecast(x, delays):
    """One lag per consequential tap in source order. No instruction decoding."""
    a, b, c, d, e, f = delays
    pulses = [256+14*(x & 1), 280+14*(x & 3)+a, 336+14*(x & 7)+a+b,
              448+14*(x & 15)+a+b+c, 672+14*(x & 16)]
    begin = 904+14*(x & 47)+a+b+c+d
    sample = pulses[4]+e+900
    ticks = sample-begin-f
    require(0 <= ticks < 896, "Off the table")
    pair, phase = divmod(ticks, 28)
    # Last tick of the row returns to its first level.
    selected = (2*pair + (14 <= phase < 27)) ^ 47
    ends = [t+4 for t in pulses] + [begin+895, sample+4]
    return dict(pulses=pulses, begin=begin, sample=sample, ticks=ticks, selected=selected, stops=ends)


def drives(table, plan):
    word = 0
    for i in range(32):
        t = plan["begin"]+28*i
        if not table[(2*i) ^ 47]:
            word |= interval(t, 14) | interval(t+27, 1)
        if not table[(2*i+1) ^ 47]:
            word |= interval(t+14, 13)
    return [interval(t, 4) for t in plan["pulses"]] + [word, 0]


def inspect(traces, job, table, x):
    """Resolve even the unused taps, before, during and after each wait."""
    require(job.images == table.images() and len(traces) == 7, "Wrong assembly")
    counts = [start(p) for p in job.plans]
    require(counts == [x >> i & 1 for i in range(6)]+[1], "Wrong address")
    lags = [[t.delay for t in bus] for bus, _ in job.wires]
    require(job.wires == fold.wiring(lambda i, j: lags[j][i]), "Wrong bus")
    delays = [lags[j][i] for i, j in enumerate(fold.LISTENER)]
    safe = max(map(max, lags)) <= 2
    require(all(d <= (3 if (i, j) == (4, fold.RX) else 2)
                for j, taps in enumerate(lags) for i, d in enumerate(taps)), "Unmodeled delay")
    plan = forecast(x, delays)
    slipped = delays == [0, 0, 0, 0, 3, 0]
    expected = x | 1 if slipped else x
    require(plan["selected"] == expected, "Missed the sampling window")
    predicted = drives(table, plan)
    for i, tr in enumerate(traces):
        joins = 0
        for k, delta in enumerate(lags[i]):
            joins |= predicted[k] << delta
        match(i, "raw", tr.column(19), levels((~joins, -1), tr.length))
        match(i, "drive", tr.column(16, True), levels((predicted[i],), tr.length))
        busy = interval(90, plan["stops"][i]-90)
        match(i, "busy", tr.column(14), levels((busy,), tr.length))
        require(not any(tr.column(15)) and not tr.column(16)[-1], "Passive outputs")
        for k, v in ((5, 1), (6, 0), (7, 0)):
            require(tr.column(k)[245:fold.CLOSE] == bytes([v])*(fold.CLOSE-245), "Host activity")
    actual = fold.read(traces, job)
    require(actual == table[expected] == (traces[-1].column(19)[plan["sample"]] & 1), "Wrong sample")
    return dict(x=x, word=f"{table.word:016x}", certified=safe, counts=counts, lags=lags,
                expected=table[x], answer=actual, cost=job.budget(), **plan)


GREATER = fold.Table.of(lambda x: (x & 7) > (x >> 3))
ODD = fold.Table.of(lambda x: x.bit_count() % 2)


def cases():
    # A tie at 2, then bit 0 alone changes. Flip only the tie rule.
    yield "tie", GREATER, 18, 2
    yield "win", GREATER, 19, 2
    yield "edit", fold.Table(GREATER.word ^ (1 << 18)), 18, 2
    yield "early", GREATER, 18, 0
    yield "edge", GREATER, 18, lambda i, j: 2*int(i == 4)
    yield "slip", GREATER, 18, fold.late
    yield "hidden", GREATER, 19, fold.late
    yield "first", ODD, 47, lambda i, j: 2*int(i != 4)
    yield "last", ODD, 16, lambda i, j: 2*int(i == 4)
    yield "mixed", fold.Table(0x6824b1ef9c10d7ae), 63, lambda i, j: (i+2*j) % 3
    yield "slow", fold.Table(0), 63, 2


def fold_six(runner):
    out = []
    for name, table, x, lag in cases():
        job = table.install(x, lag=lag)
        traces, _, report = bank.execute(runner, "fold-"+name, job.images, job.wires, job.plans,
                                         job.length, joined=True)
        row = inspect(traces, job, table, x)
        require(report["reference_sha256"] == parallel.identity(traces, job.periods), "Trace ordering")
        report.update(**row, **row["cost"], rx_port=6, periods=job.periods, shifts=tuple(map(tuple, row["lags"])),
                      frames=[[(t, q.packet) for t, q, _ in p.frames] for p in job.plans])
        out.append(report)
    paired(out[0], out[1], Opcode.START, 1 << 96, owner=0)
    require([r["answer"] for r in out[:7]] == [0, 1, 1, 0, 0, 1, 1], "Expected tie experiment")
    require(out[7]["ticks"] == 0 and out[8]["ticks"] == 894, "Both ends of the timing range")
    return out
