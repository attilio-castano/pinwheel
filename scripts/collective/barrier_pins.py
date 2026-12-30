"""The first rise chooses a common time origin. All devices have the same image."""
from streaming_transport import Code, Opcode, bits_left
from streaming_wire_cases import require

from . import bank
from .count_pins import check, wiring
from .counting import (BOOT, Paths, common, decode, follow, image, predict, release, ticks, width)
from .final_pins import match
from .programs import bits

PRIME = 490
READY = 92  # first blocked boundary after START


def arrival(level, k):
    """A local input. A difference of k+1 leaves room for the cardinality."""
    return level*(k+1)


def unpack(t, k):
    return divmod(t-337-5*k, k+1)


def origin(raw, own):
    """Start watching just after fetching the first instruction."""
    return next(t-READY for t in range(own+READY, len(raw)) if raw[t] == 3)


def prepare(n, *, prime=True):
    ims = (image(barrier=True),)*n
    plans = bank.plans(ims)
    if prime:
        bank.launch(plans, [0]*n, 0)
        for plan in plans:
            bank.close(plan, 65537, 245)
            require(plan.end == PRIME, "Expected two host commands")
    return ims, plans


def primed(tr, log):
    raw = tr.column(19)
    require(raw[:91] == bytes([3])*91 and raw[91:PRIME] == bytes([2])*(PRIME-91),
            "The idle mask was not armed")
    check(log, 65537, 0, [])


def run(runner, name, tasks, *, late=()):
    """Independently measure the origin after each START, including on reuse."""
    n = len(tasks[0][0])
    ims, plans = prepare(n)
    cases, base = [], PRIME
    for job, (rows, offsets) in enumerate(tasks):
        k = width(rows)
        require(len(rows) == len(offsets) == n and min(offsets) >= 0, "Rendezvous inputs")
        tag, h = 65538+job, max(offsets)
        w = ticks(rows, Paths(phases=late)) if late else predict(rows)
        end = base+h+release(k)+245+max(late, default=0)
        for i, (plan, own, row) in enumerate(zip(plans, offsets, rows, strict=True)):
            bank.launch([plan], [k], base+own)
            for j, (t, _) in enumerate(follow(k, w.raw[i])):
                data = bits_left(bits(row[64*j:64*j+64]))
                plan.add(base+h+t+(late[i] if late else 0), Opcode.EXCHANGE64,
                         tag=tag, tx_offset=64*j, data=data)
            bank.close(plan, tag, end-245)
        cases.append((rows, offsets, base, tag, end, w))
        base = end
    traces, logs, report = bank.execute(runner, name, ims, wiring(Paths(), n), plans,
                                        base, joined=True)
    for tr, log in zip(traces, logs, strict=True):
        primed(tr, log)
    items = []
    for rows, offsets, base, tag, end, w in cases:
        k, h, answer = width(rows), max(offsets), common(rows)
        stops = []
        for i, (tr, log, plan, own) in enumerate(zip(traces, logs, plans, offsets, strict=True)):
            raw = tr.column(19)[base:end]
            observed = origin(raw, own)
            require(observed == h, "Participant saw a different rendezvous")
            stop = w.stopped[i]
            tail = end-base-h-stop-1
            match(i, "line", raw, bytes([2])*(h+READY)+w.raw[i][READY:stop+1]+bytes([2])*tail)
            drive = bytes([1])*(own+READY)+bytes(h-own)+w.drives[i][READY:stop+1]+bytes([1])*tail
            match(i, "sinks", tr.column(16, True)[base:end], drive)
            busy = [j-base for j in tr.stops() if base <= j < end]
            require(busy == [h+stop], "Unexpected BUSY fall")
            stops.append(busy[0])
            live = follow(k, raw[observed:])
            sent = [j-base-observed for j, req, _ in plan.frames
                    if base <= j < end and req.opcode == Opcode.EXCHANGE64]
            require(sent == [t+(late[i] if late else 0) for t, _ in live], "Noncausal refill")
            check(log, tag, k, live)
            if late:
                require(stop == 361 and decode(stop, k) != answer, "Expected a silent error")
            else:
                require(decode(busy[0]-observed, k) == answer, "Wrong count from local timer")
                if h % (k+1) == 0:
                    require(unpack(busy[0], k) == (h//(k+1), answer), "Wrong joint answer")
        items.append(dict(rows=rows, offsets=offsets, count=answer, stopped=stops, base=base))
    report.update(commands=sum(3+len(log) for log in logs), idle=1, late=late, cases=items,
                  wall=end+BOOT)
    return report


def absent(runner, prime):
    """One participant never sends START. End the observation while waiting."""
    ims, plans = prepare(2, prime=prime)
    b = PRIME if prime else 0
    bank.launch(plans[:1], [4], b)
    name = "barrier-missing" if prime else "barrier-cold"
    tr, logs, report = bank.execute(runner, name, ims, wiring(Paths(), 2), plans, b+800,
                                     joined=True)
    for i, (pt, log) in enumerate(zip(tr, logs, strict=True)):
        if prime:
            primed(pt, log)
        raw = pt.column(19)[b:]
        wanted = bytes([2])*800 if prime else bytes([3])*91+bytes([2])+bytes([3])*(800-92)
        match(i, "absent", raw, wanted)
    require(tr[0].column(14)[-1] and not tr[1].column(14)[-1] and
            logs[0][-1].valid and logs[0][-1].code == Code.ACCEPTED, "Wait status")
    report.update(idle=1, false_ready=not prime, armed=prime, observed=800)
    return report


def barriers(runner):
    k = 257
    rows = ("1"*k, ("11110"*52)[:k], ("011"*86)[:k])
    arrivals = tuple(arrival(i, k) for i in (0, 7, 3))
    return [run(runner, "barrier", [(("11", "11", "00"), (745, 0, 13)),
            (rows, arrivals), (("1", "1", "1"), (19, 19, 19))])]


def barrier_controls(runner):
    return [absent(runner, True), absent(runner, False),
            run(runner, "barrier-late", [(("1111", "0111"), (0, 745))], late=(0, 1))]
