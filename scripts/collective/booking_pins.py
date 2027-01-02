"""Can an ordinary stream and guard really schedule the common dates?

One data line X carries every provider. One return G lets the guard
report every selected action. All hosts run fixed command sequences.
Compare timing, decisions and whole waveforms against separate models.
"""
from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import Code, Opcode, bits_left
from streaming_wire_cases import require

from . import bank, booking
from .feedback_pins import START, export
from .lanes import TAG, inspect
from .programs import HALT, binary, bits

EXAMPLE = ("001", "101", "010", "000", "111", "001", "101", "111",
           "011", "110", "001", "000", "111", "110", "011", "010",
           "111", "000", "110", "001", "111", "010")


def images(p, ratio, collect):
    require(ratio in (1, 2) and p.symbol % ratio == 0, "Clock ratio")
    interval = p.symbol//ratio
    require(interval >= (8 if collect else 4), "Host service limit")
    low = 4-ratio if collect else 1
    data = Cell(low_cycles=low, high_cycles=interval-low-1, transmit=True,
                receive=collect, tx_enable_mode=True)
    guard = Cell(low_cycles=p.low, high_cycles=p.high, high_enabled=1)
    return lower([Instruction("stream", data), HALT]), lower([
        Instruction("stream", guard, Guard(1, 1)), HALT])


def script(host, word, interval, collect, *, overlap=False):
    n = len(word)
    if not collect or (n <= 64 and not overlap):
        bank.supply(host, TAG, 0, word, interval)
        bank.close(host, TAG, START+interval*n, n if collect else 0, offset=n)
        return
    host.add(245, Opcode.EXCHANGE64, tag=TAG, tx_offset=0, data=bits_left(bits(word[:64])))
    for i in range(0, n, 32):
        start = min(n, i+64)
        end = min(n, i+32) if overlap else i+32
        read = max(host.end, START+interval*end-77)
        host.add(read, Opcode.EXCHANGE32 if start < n else Opcode.EXCHANGE0,
                 tag=TAG, tx_offset=start, rx_ack=i,
                 data=bits_left(bits(word[start:start+32])) if start < n else 0)
    host.add(host.end, Opcode.EXCHANGE0, tag=TAG, tx_offset=n, rx_ack=n)
    host.add(host.end, Opcode.RELEASE, tag=TAG)


def levels(p, ratio, words, forward, budget, length, *, eligible=None):
    """Construct X and G directly from the drive intervals and guard tests."""
    start = START*ratio
    x = bytearray([1])*length
    for word, delay in zip(words, forward, strict=True):
        for j, bit in enumerate(word):
            if bit == "0":
                t = start+j*p.symbol+delay
                x[t:t+p.symbol-ratio] = bytes(p.symbol-ratio)
    t = start+p.scale if eligible is None else eligible
    tests = []
    while len(tests) < budget:
        t = x.index(1, t)
        tests.append(t)
        t += p.stride
    release = p.high+3
    stop = tests[-1]+release
    require(stop < length, "Guard missed deadline")
    g = bytearray(length)
    first = start+p.scale+2 if eligible is None else eligible+2
    g[:first] = bytes([1])*first
    for t in tests[:-1]:
        g[t+release:t+release+p.scale] = bytes([1])*p.scale
    g[stop:] = bytes([1])*(length-stop)
    return x, g, tests, stop


def trial(runner, name, rows, *, s=4, ratio=1, collect=True, forward=None, back=None,
          extra=0, wrong=None, corrupted=()):
    """Only the public width, duration and clock ratio determine host timing."""
    r, (n, m) = len(rows), booking.shape(rows[0])
    p = booking.Plan(m, s)
    source, guard = images(p, ratio, collect)
    words = [p.tx(row, collect) for row in rows]
    count, interval = p.length(n, collect), p.symbol//ratio
    budget = p.budget(n)+extra
    forward = (0,)*r if forward is None else forward
    back = (0,)*r if back is None else back
    require(all(len(w) == count for w in words) and len(forward) == len(back) == r, "Trial shape")
    clocks = (ratio,)*r+(1,)
    ports = [source]*r+[guard]
    line = tuple(bank.Tap(i, 0, d) for i, d in enumerate(forward))
    wires = [((bank.Tap(r, 0, d),) if collect else (), ()) for d in back]+[(line, ())]
    hosts = bank.plans(ports)
    bank.launch(hosts[:r], [count]*r, 0)
    for h, w in zip(hosts[:r], words, strict=True):
        script(h, w, interval, collect)
    # Put the first test in the low header. The pre-edge return pin
    # goes low two clocks later. A high header boundary starts the run.
    bank.launch(hosts[r:], [budget], START*ratio-90)
    origin = START*ratio+p.symbol+n*p.date-ratio+1
    bank.close(hosts[r], TAG, origin+p.latest(n)+ratio)
    length = max(h.end*k for h, k in zip(hosts, clocks, strict=True))
    length += (-length) % ratio
    traces, logs, result = bank.execute(runner, name, ports, wires, hosts, length,
                                        joined=True, periods=clocks)

    for tr, log in zip(traces, logs, strict=True):
        inspect(log)
        require(all(q.valid and q.code == Code.ACCEPTED for q in log), "Transaction failed")
        require(len(tr.stops()) == 1, "Expected one completion per port")
    bank.receipt(logs[r], TAG)
    when = traces[r].stops()[0]
    lag = when-origin
    decoded = p.read(n, origin, when, lateness=ratio-1)
    # Recompute independently from the private rows and all legal skips.
    days = booking.approvals(rows)
    score, choices = booking.first(days)
    jobs, pending = booking.bookings(choices, m)
    require(score == booking.optimum(days) and score//p.stages == len(jobs), "Schedule mismatch")
    require((score if wrong is None else wrong) == decoded and
            (wrong is None or decoded != score), "Unexpected result")
    require(0 <= lag-p.delay(n, decoded) < ratio, "Off-phase stop")

    x, g, hits, stop = levels(p, ratio, words, forward, budget, length)
    require(stop == when and x == bytes(v & 1 for v in traces[r].column(19)), "Guard input or stop")
    require(g == bytes(1-(v & 1) for v in traces[r].column(16, before=True)), "Guard drive")
    rx = []
    for i, (tr, log) in enumerate(zip(traces[:r], logs[:r], strict=True)):
        require(tr.stops() == [START+count*interval-1], "Provider stalled")
        if not collect:
            bank.receipt(log, TAG, count)
            continue
        answer = bank.receipt(log, TAG, count, count) if count <= 64 else export(log, count)
        first = START+1-ratio
        require(answer == binary(v & 1 for v in tr.column(19)[first:first+count*interval:interval]),
                "Wrong capture time")
        expected = "".join("".join("1" if a == j else "0" for j in reversed(range(m)))
                           for a in choices)
        require((answer[1+m:] != expected) == (i in corrupted), "Return path failure")
        if i not in corrupted:
            require(p.selected(n, answer) == choices, "Wrong choices")
        try:
            returned = p.cross_check(n, answer, decoded)
        except RuntimeError:
            require(i in corrupted or wrong is not None, "Unexpected check failure")
        else:
            require(wrong is None and i not in corrupted and returned == (jobs, pending),
                    "Missed specified error")
        rx.append(answer)
    result.update(dates=days, rows=rows, checkpoints=m, scale=s, bits=count, budget=budget,
                  tx=words, rx=rx, periods=clocks, forward=forward, back=back, origin=origin,
                  stop=when, delay=lag, matches=hits, decoded=decoded, score=score,
                  selected=choices, completed=jobs, pending=pending, corrupted=corrupted,
                  wall=length+max(a*b for a, b in zip(result["boot"], clocks, strict=True)),
                  commands=sum(1+len(im.words)+len(q) for im, q in zip(ports, logs, strict=True)))
    return result


def distribute(days, r):
    """Test fixture. Vary which contributor denies each checkpoint."""
    return tuple(tuple("".join(b if (2*t+j+t//3) % r == i else "1" for j, b in enumerate(day))
                       for t, day in enumerate(days)) for i in range(r))


def bookings(runner):
    rows = distribute(EXAMPLE, 4)
    change = (rows[0][:1]+("001",)+rows[0][2:], *rows[1:])
    return [
        trial(runner, "book-example", rows, back=(0, 1, 2, 3)),
        trial(runner, "book-cancel", change, back=(0, 1, 2, 3)),
        trial(runner, "book-empty", distribute(("00",)*7, 2)),
        trial(runner, "book-every", [("11",)*9]*2),
        trial(runner, "book-fast", distribute(EXAMPLE*4, 3), s=2, collect=False),
        trial(runner, "book-slow", distribute(EXAMPLE*3, 2), s=5, back=(4, 2)),
        trial(runner, "book-wide", distribute(("1"*33,)*68, 2), back=(3, 0)),
        trial(runner, "book-skew", rows, s=8, ratio=2,
              forward=(0, 1, 0, 1), back=(0, 4, 5, 6)),
        trial(runner, "book-mixed", distribute(EXAMPLE*5, 3), s=8, ratio=2,
              forward=(1, 0, 1), back=(3, 0, 6)),
        trial(runner, "book-deny", [("00",)*46]*2, s=8, ratio=2, forward=(0, 1), back=(6, 6)),
        trial(runner, "book-allow", [("11",)*48]*2, s=8, ratio=2, forward=(0, 1), back=(6, 6)),
    ]


def booking_controls(runner):
    rows = distribute(EXAMPLE, 2)
    return [
        trial(runner, "book-low", rows, extra=-1, wrong=22),
        trial(runner, "book-high", rows, extra=1, wrong=12),
        trial(runner, "book-late", rows, back=(3, 4), corrupted=(1,)),
        trial(runner, "book-edge", rows, s=8, ratio=2, forward=(0, 1), back=(6, 7),
              corrupted=(1,)),
    ]
