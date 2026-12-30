"""Public execution of an intersection count. No peer learns another input to refill."""
from dataclasses import asdict

from streaming_transport import Code, Opcode, bits_left
from streaming_wire_cases import require

from . import bank
from .bank import Tap
from .counting import (BEGIN, BOOT, Paths, common, deadline, decode, fixed, follow, gap, image,
                       predict, release, ticks, width)
from .final_pins import match
from .programs import bits


def wiring(paths, n):
    return tuple((tuple(Tap(j, h, d) for j, d in enumerate(delays) for h in (0, 1)), ())
                 for delays in paths.inputs(n))


def script(plans, rows, base, tag, paths, linked, raw):
    k = width(rows)
    for i, (p, row, d) in enumerate(zip(plans, rows, paths.starts(len(rows)), strict=True)):
        bank.launch([p], [k], base+d)
        # In linked mode this is a candidate replay. Check the same policy
        # against each device's returned pin history independently below.
        tx = follow(k, raw[i]) if linked else fixed(k)
        j = 0
        for t, size in tx:
            op = Opcode.EXCHANGE64 if size == 64 else Opcode.EXCHANGE32
            chunk = row[j:j+size]
            p.add(base+d+t, op, tag=tag, tx_offset=j, data=bits_left(bits(chunk)))
            j += len(chunk)
        require(j == k, "Unsent suffix")
        bank.close(p, tag, base+d+deadline(k, paths.low))
    return max(p.end for p in plans)


def check(log, tag, k, tx):
    replies = [q for q in log if q.tag == tag]
    require(len(replies) == 2+len(tx) and all(r.valid and r.code == Code.ACCEPTED and
            not r.rx_valid for r in replies), "Incomplete replies")
    require(replies[0].busy and not replies[-1].busy and not replies[-1].retained, "Owner leak")
    accepted = 0
    for (_, m), reply in zip(tx, replies[1:-1], strict=True):
        accepted = min(k, accepted+m)
        require(reply.tx_accepted == accepted, "TX not accepted")


def inspect(pts, logs, plans, rows, base, tag, paths, linked, wave, stop, wrong):
    k = width(rows)
    done, posts = [], []
    for i, (pt, log, plan, d) in enumerate(zip(pts, logs, plans, paths.starts(len(rows)),
                                                strict=True)):
        raw = pt.column(19)[base:stop]
        drive = pt.column(16, True)[base:stop]
        n = len(wave.raw[i])
        require(n <= len(raw), "Predicted response after the observed close")
        match(i, "line", raw, wave.raw[i][:n]+bytes([3])*(len(raw)-n))
        match(i, "sinks", drive, wave.drives[i][:n]+bytes(len(raw)-n))
        busy = [j-base for j in pt.stops() if base <= j < stop]
        require(busy == [wave.stopped[i]], "BUSY stopped at the wrong clock")
        done.append(busy[0])
        live = follow(k, raw) if linked else fixed(k)
        sent = [(j-base-d, req.opcode) for j, req, _ in plan.frames
                if base <= j < stop and req.opcode in (Opcode.EXCHANGE32, Opcode.EXCHANGE64)]
        require(sent == [(j, Opcode.EXCHANGE64 if m == 64 else Opcode.EXCHANGE32)
                         for j, m in live], "The observed line did not generate the script")
        check(log, tag, k, live)
        posts.append(live)
    answer = common(rows)
    if wrong is None:
        require(all(decode(t, k, paths.low) == answer for t in done), "Wrong cardinality")
    else:
        cost, step = gap(paths.low)
        expect = BEGIN+cost*k+step*answer
        require(done == wrong and any(t != expect for t in done), "Expected failure")
    return dict(rows=rows, base=base, tag=tag, stopped=done, count=answer, posts=posts,
                elapsed=stop-base)


def run(runner, name, cases, paths=Paths(), *, linked=False, wrong=None):
    r = len(cases[0])
    programs = (image(paths.low),)*r
    plans = bank.plans(programs)
    jobs, base = [], 0
    for j, rows in enumerate(cases):
        require(len(rows) == r and (not linked or paths == Paths()), "Unscheduled paths")
        tag = 65537+j
        wave = predict(rows, paths) if wrong is None else ticks(rows, paths)
        stop = script(plans, rows, base, tag, paths, linked, wave.raw)
        if linked:
            require(stop-base == release(width(rows))+245,
                    "Late final reply")
        jobs.append((rows, base, tag, paths, linked, wave, stop, wrong))
        base = stop
    pts, logs, report = bank.execute(runner, name, programs, wiring(paths, r), plans,
                                     base, joined=True)
    require(set(report["boot"]) == {BOOT}, "Installation length")
    report.update(paths=asdict(paths), linked=linked, wall=base+BOOT,
                  commands=sum(len(log)+3 for log in logs),
                  cases=[inspect(pts, logs, plans, *job) for job in jobs])
    return report


def counts(runner):
    short = [("0", "1"), ("1", "1"), ("10", "01"), ("0000", "1111"),
             ("1111", "1011"), ("10"*32, "11"*32)]
    wide = [("1"*288, "1"*288), ("0"*288, "1"*288), ("10"*144, "101"*96)]
    return [run(runner, "duration", short+wide),
            run(runner, "duration-paced", wide+[
                ("1"*65, "1"*65), ("1"*129, "1"*129), ("1"*257, "0"*257)], linked=True),
            run(runner, "duration-skew", [short[4], short[5]], Paths(phases=(0, 2))),
            run(runner, "duration-guard", short, Paths(3, delays=((0, 1), (1, 0))))]


def count_controls(runner):
    return [run(runner, "duration-offset", [("1111", "0111")], Paths(phases=(0, 1)),
                wrong=[361, 361]),
            run(runner, "duration-late", [("1111", "1011")], Paths(phases=(0, 3)),
                wrong=[355, 357]),
            run(runner, "duration-path", [("1111", "1011")],
                Paths(3, delays=((0, 2), (0, 0))), wrong=[368, 367]),
            run(runner, "duration-old", [("1111", "1111")],
                Paths(delays=((1, 1), (1, 1))), wrong=[356, 356])]


def census(r=128, k=2048):
    """A run of shared positions, unique absences, then mixed densities."""
    return tuple("".join("1" if j < k//4 or (j*17+13*j//r) % r != i or j%7 == 0
                         else "0" for j in range(k)) for i in range(r))


def count_large(runner):
    report = run(runner, "duration-all", [census()], linked=True)
    require(report["wall"] == 13607 and report["commands"] == 128*37
            and len(set(report["cases"][0]["stopped"])) == 1, "Large census")
    return [report]
