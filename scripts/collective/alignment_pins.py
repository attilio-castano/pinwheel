"""A fixed host script for the ordered matching network.

One or more transmitters and two identical guards per row. X is the
wired offer, C the strobe, G the phase-dependent internal pin, V the
answer and the input to the next row. No host computes a score or
changes a stimulus after launch.
"""
from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import Code, MAX_BITS
from streaming_wire_cases import require

from . import alignment as al, bank
from .booking_pins import script
from .feedback_pins import START, export
from .lanes import TAG, inspect
from .programs import HALT, binary

FIRST = START+2
STEP = 8


def images():
    data = Cell(low_cycles=6, high_cycles=1, low_enabled=2, transmit=True, receive=True,
                tx_enable_mode=True)
    guard = Cell(low_cycles=5, high_cycles=1, high_enabled=1)
    return lower([Instruction("stream", data), HALT]), lower([
        Instruction("stream", guard, Guard(3, 3)), HALT])


def offer(row):
    return binary(b == "0" for b in row)+"1"


def tx_drive(t, word, length):
    """Pre-edge enables. Pin 1 sinks from the initial wait until each high."""
    levels = bytearray(length)
    levels[t-FIRST+92:t-2] = bytes([2])*(START-92)
    for bit in word:
        enabled = int(bit == "0")
        levels[t-2:t+6] = bytes([enabled+2]*6+[enabled, 2])
        t += STEP
    require(len(levels) == length, "Short source session")
    return levels


def source(t, row, length):
    return tx_drive(t, offer(row), length)


def released(t, x, y, count):
    """Predict one whole guard from pin searches, including the last fetch."""
    inputs = bytes(a & b for a, b in zip(x, y, strict=True))
    g = bytearray(len(x))
    g[:t+2] = bytes([1])*(t+2)
    hits = []
    for _ in range(count):
        t = inputs.index(1, t)
        hits.append(t)
        g[t+4:t+10] = bytes([1])*6
        t += STEP
    stop = hits[-1]+4
    require(len(g) == len(x) and stop < len(x), "Short drain session")
    g[stop:] = bytes([1])*(len(x)-stop)
    return g, hits


def shift(wave, lag):
    require(type(lag) is int and 0 <= lag < len(wave), "Delay")
    return bytes([1])*lag+wave[:len(wave)-lag]


def cut(rise, above, row, start):
    """Independent prediction from the scalar optimum and the row.

    The first guard consumes a credit except on an incoming rise.
    The second consumes one except on an outgoing rise. The tail
    consumes one each period until the respective budgets run out.
    """
    t, w, r = start, [], []
    for b, p, q, a, c in zip(row, above[:-1], above[1:], rise[:-1], rise[1:], strict=True):
        if p == q:
            w.append(t + (0 if p == a and b == "0" else 5))
        if a == c:
            r.append(t+4)
        t += STEP
    x, y = above[-1], rise[-1]
    w.extend(t+5*(y-x)+STEP*j for j in range(x+1))
    r.extend(t+4+STEP*j for j in range(y+1))
    return w, r


def recover(received, stops):
    """Check legality and both timestamps per row, without consulting a single offer."""
    _, n = al.shape(received)
    al.choices(received)
    p = 0
    for i, (row, times) in enumerate(zip(received, stops, strict=True)):
        start, q = FIRST+STEP*i, row.count("1")
        require(tuple(times) == (start+STEP*(n+p)+4+5*(q-p), start+STEP*(n+q+1)),
                "Signals disagree with timestamps")
        p = q
    return al.trace(received)


def trial(runner, name, groups, *, vertical=0, back=0, wrong=None):
    rows = al.union(groups)
    h, n = al.shape(rows)
    count = n+1
    require(count <= MAX_BITS, "Long alignment")
    tx, guard = images()
    ports, wires, layout = [], [], []
    for group in groups:
        a = len(ports)
        w, r = a+len(group), a+len(group)+1
        sources = range(a, w)
        layout.append((sources, w, r))
        ports.extend([tx]*len(group)+[guard, guard])
        wires.extend([((bank.Tap(r, 0, back),), ())]*len(group))
        wires.append((tuple(bank.Tap(j, 0) for j in sources),
                      (bank.Tap(a-1, 0, vertical),) if a else ()))
        wires.append(((bank.Tap(w, 0),), (bank.Tap(a, 1),)))
    hosts = bank.plans(ports)
    for i, (sources, w, r) in enumerate(layout):
        for k, row in zip(sources, groups[i], strict=True):
            plan = hosts[k]
            bank.launch([plan], [count], 0)
            script(plan, offer(row), STEP, True, overlap=True)
            plan.frames = [(t+STEP*i, req, size) for t, req, size in plan.frames]
        start = FIRST+STEP*i
        for k, phase in ((w, 0), (r, 4)):
            bank.launch([hosts[k]], [count], start+phase-96)
            bank.close(hosts[k], TAG, start+STEP*(n+i+4))
    length = max(host.end for host in hosts)
    traces, logs, result = bank.execute(runner, name, ports, wires, hosts, length, joined=True)

    for tr, log in zip(traces, logs, strict=True):
        inspect(log)
        require(all(q.valid and q.code == Code.ACCEPTED for q in log), "Transaction failed")
        require(len(tr.stops()) == 1, "Expected one completion per port")
    table = al.optimum(rows)
    rises = al.stream(rows)
    require(al.scores(rises) == table, "Wrong streaming recurrence")
    v = bytes([1])*length
    rx, events, stops, received = [], [], [], []
    for i, (sources, w, r) in enumerate(layout):
        start = FIRST+STEP*i
        en = source(start, rows[i], length)
        x, c = bytes(1-(u & 1) for u in en), bytes(1-(u >> 1) for u in en)
        g, first = released(start, x, shift(v, vertical), count)
        v, second = released(start+4, g, c, count)
        for k, levels, hits in ((w, g, first), (r, v, second)):
            bank.receipt(logs[k], TAG)
            require(traces[k].column(16, before=True) == bytes(1-a for a in levels), "Guard pulse")
            require(traces[k].stops() == [hits[-1]+4], "Guard stopped off phase")
        events.append((first, second))
        stops.append((first[-1]+4, second[-1]+4))
        if not vertical:
            require((first, second) == cut(table[i+1], table[i], rows[i], start),
                    "Unexpected hit sequence")
            p, q = table[i][-1], table[i+1][-1]
            require(stops[-1] == (start+STEP*(n+p)+4+5*(q-p), start+STEP*(n+q+1)),
                    "Timestamp error")
        replies = []
        for k, row in zip(sources, groups[i], strict=True):
            tr = traces[k]
            require(tr.column(16, before=True) == source(start, row, length), "Data or strobe")
            require(tr.stops() == [start+STEP*count-3], "Stalled source")
            answer = export(logs[k], count)
            sample = start+1
            require(answer == binary(u & 1 for u in tr.column(19)[sample:sample+STEP*count:STEP]),
                    "Sample phase")
            replies.append(answer)
        require(len(set(replies)) == 1 and replies[0][0] == "1", "Inconsistent row")
        rx.append(replies)
        received.append(binary(b == "0" for b in replies[0][1:]))
    expected = rises if wrong is None else wrong
    require(tuple(received) == expected and (wrong is None or wrong != rises), "Unexpected optimum")

    try:
        chain = recover(received, stops)
    except RuntimeError:
        require(wrong is not None, "Unexpected rejection")
        chain = ()
    else:
        require(wrong is None, "Undetected control")
        require(len(chain) == table[-1][-1] and all(rows[i][j] == "1" for i, j in chain)
                and all(i < s and j < t for (i, j), (s, t) in zip(chain, chain[1:])), "Bad witness")
        require(al.stream(al.supports(received)) == rises, "Lossy pruning")
    result.update(groups=groups, rows=rows, height=h, width=n, bits=count, rx=rx, stop=stops,
                  matches=events, vertical=vertical, back=back, received=received, witness=chain,
                  expected=rises, scores=table, wall=length+max(result["boot"]),
                  commands=sum(1+len(im.words)+len(q) for im, q in zip(ports, logs, strict=True)))
    return result


def single(rows):
    return tuple((r,) for r in rows)


def panel(h, n, suppliers):
    """Each lane alone has at most one third of the jobs in the three-lane case.

    Keep a diagonal, then spare offers at arbitrary positions. Each row
    has one active lane, and the shared fixture also mixes lanes.
    """
    groups = []
    for i in range(h):
        group = []
        for k in range(suppliers):
            group.append(binary(k == i % suppliers and
                                (j == i*n//h or (73*i+31*j+17*i*j) % 137 == 0)
                                for j in range(n)))
        groups.append(tuple(group))
    return tuple(groups)


def alignments(runner):
    trap = tuple("0"*j+"1"+"0"*(5-j) for j in (5, 1, 2, 3, 4, 5))
    changed = ("100001", *trap[1:])
    shared = (("010011", "000001"), ("000100", "100000", "000001"), ("100101",))
    return [
        trial(runner, "align-zero", single(("0"*7,)*4)),
        trial(runner, "align-full", single(("1"*4,)*7)),
        trial(runner, "align-trap", single(trap)),
        trial(runner, "align-add", single(changed)),
        trial(runner, "align-lcs", single(al.equality("PINWHEEL", "TWINWHEELS"))),
        trial(runner, "align-lcs-min", single(al.supports(al.stream(al.equality("PINWHEEL", "TWINWHEELS"))))),
        trial(runner, "align-shared", shared),
        trial(runner, "align-panel", panel(12, 127, 3), back=1),
    ]


def alignment_controls(runner):
    return [
        trial(runner, "align-vertical", single(("00", "00")), vertical=1, wrong=("00", "11")),
        trial(runner, "align-return", single(("01", "10")), back=2, wrong=("11", "11")),
        trial(runner, "align-silent", single(("0",)), back=2, wrong=("1",)),
    ]


def alignment_long(runner):
    return [trial(runner, "align-long", panel(8, 2048, 1))]
