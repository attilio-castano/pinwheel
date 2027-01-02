"""Predict public pins from the six-bit address, then match all of them."""
from streaming_transport import Opcode
from streaming_wire_cases import require

from . import bank, fold, parallel, script_pins
from .bank import start
from .checks import interval, levels, match, paired
from .slots import ACCEPT


def forecast(x, delays, pitch=28):
    """One lag per consequential tap in source order. No instruction decoding."""
    first, mark, base, listen = {27: (13, 672, 904, 876), 28: (14, 672, 904, 900),
                                 29: (14, 680, 920, 931)}[pitch]
    a, b, c, d, e, f = delays
    units = [first*(x & 1)] + [pitch*((x & (1 << i))//2) for i in range(1, 6)]
    pulses = [256+units[0], 280+sum(units[:2])+a, 336+sum(units[:3])+a+b,
              448+sum(units[:4])+a+b+c, mark+units[4]]
    begin = base+sum(units[:4])+units[5]+a+b+c+d
    sample = pulses[4]+e+listen
    ticks = sample-begin-f
    require(0 <= ticks < 32*pitch, "Off the table")
    pair, phase = divmod(ticks, pitch)
    # Last tick of the row returns to its first level.
    selected = (2*pair + (first <= phase < pitch-1)) ^ 47
    ends = [t+4 for t in pulses] + [begin+32*pitch-1, sample+4]
    return dict(pulses=pulses, begin=begin, sample=sample, ticks=ticks, selected=selected, stops=ends)


def drives(table, plan):
    word = 0
    pitch = table.pitch
    first = 13 if pitch == 27 else 14
    for i in range(32):
        t = plan["begin"]+pitch*i
        if not table[(2*i) ^ 47]:
            word |= interval(t, first) | interval(t+pitch-1, 1)
        if not table[(2*i+1) ^ 47]:
            word |= interval(t+first, pitch-first-1)
    return [interval(t, 4) for t in plan["pulses"]] + [word, 0]


def inspect(traces, job, table, x):
    """Resolve even the unused taps, before, during and after each wait."""
    require(job.images == table.images() and len(traces) == 7, "Wrong assembly")
    counts = [start(p) for p in job.plans]
    require(counts == [x >> i & 1 for i in range(6)]+[1], "Wrong address")
    lags = [[t.delay for t in bus] for bus, _ in job.wires]
    require(job.wires == fold.wiring(lambda i, j: lags[j][i]), "Wrong bus")
    delays = [lags[j][i] for i, j in enumerate(fold.LISTENER)]
    safe = max(map(max, lags)) <= 2 or table.pitch == 29
    require(all(d <= (3 if (i, j) == (4, fold.RX) else 2)
                for j, taps in enumerate(lags) for i, d in enumerate(taps)), "Unmodeled delay")
    plan = forecast(x, delays, table.pitch)
    slipped = delays == [0, 0, 0, 0, 3, 0]
    expected = {27: x ^ 1, 28: x | 1, 29: x}[table.pitch] if slipped else x
    require(plan["selected"] == expected, "Missed the sampling window")
    predicted = drives(table, plan)
    for i, tr in enumerate(traces):
        joins = 0
        for k, delta in enumerate(lags[i]):
            joins |= predicted[k] << delta
        match(i, "raw", tr.column(19), levels((~joins, -1), tr.length))
        match(i, "drive", tr.column(16, True), levels((predicted[i],), tr.length))
        busy = interval(ACCEPT, plan["stops"][i]-ACCEPT)
        match(i, "busy", tr.column(14), levels((busy,), tr.length))
        require(not any(tr.column(15)) and not tr.column(16)[-1], "Passive outputs")
        tr.quiet(job.release)
    actual = fold.read(traces, job)
    for i, (script, trace, count) in enumerate(zip(table.scripts(), traces, counts, strict=True)):
        script_pins.unserviced(i, script, trace, count, str(actual) if i == fold.RX else "")
    require(actual == table[expected] == (traces[-1].column(19)[plan["sample"]] & 1), "Wrong sample")
    return dict(x=x, word=f"{table.word:016x}", certified=safe, counts=counts, lags=lags,
                expected=table[x], answer=actual, cost=job.budget(), pitch=table.pitch,
                exposed=table.exposed(), for_input=table.fastest([x]).pitch, for_all=table.fastest().pitch,
                **plan)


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


def replay(runner, trials):
    out = []
    for name, table, x, lag in trials:
        job = table.install(x, lag=lag)
        traces, _, report = bank.execute(runner, "fold-"+name, job.images, job.wires, job.plans,
                                         job.length, joined=True)
        row = inspect(traces, job, table, x)
        require(report["reference_sha256"] == parallel.identity(traces, job.periods), "Trace ordering")
        report.update(**row, **row["cost"], rx_port=6, periods=job.periods, shifts=tuple(map(tuple, row["lags"])),
                      frames=[[(t, q.packet) for t, q, _ in p.frames] for p in job.plans])
        out.append(report)
    return out


def fold_six(runner):
    out = replay(runner, cases())
    paired(out[0], out[1], Opcode.START, 1 << 96, owner=0)
    require([r["answer"] for r in out[:7]] == [0, 1, 1, 0, 0, 1, 1], "Expected tie experiment")
    require(out[7]["ticks"] == 0 and out[8]["ticks"] == 894, "Both ends of the timing range")
    return out


def fold_pitch(runner):
    def trials():
        for width in (27, 29):
            table = fold.Table(GREATER.word, width)
            for x in (17, 18, 19):
                yield f"late-{width}-{x}", table, x, fold.late
            odd = fold.Table(ODD.word, width)
            yield f"first-{width}", odd, 47, lambda i, j: 2*int(i != 4)
            lag = fold.late if width == 29 else lambda i, j: 2*int(i == 4)
            yield f"last-{width}", odd, 16, lag
        yield "mixed-29", fold.Table(0x6824b1ef9c10d7ae, 29), 63, lambda i, j: (i+2*j) % 3

    out = replay(runner, trials())
    require([r["answer"] for r in out[:3]] == [0, 1, 0], "Both sides of a pair can slip")
    require([r["answer"] for r in out[5:8]] == [0, 0, 1], "Both sides repaired")
    for i in (0, 5):
        require([r["for_input"] for r in out[i:i+3]] == [27, 29, 28], "Three different choices")
        require(out[i+3]["ticks"] == 0 and out[i+4]["ticks"] == 32*out[i]["pitch"]-2,
                "Both ends of the timing range")
    return out
