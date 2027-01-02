"""Independent checks of a continuous two-wire trace, including both warm uploads."""
from streaming_transport import Flags, Opcode, command
from streaming_wire_cases import require

from . import bank, echo, fold, fold_pins, parallel, two_wires as w
from .final_pins import match
from .quiet_pins import interval, levels
from .seven import Election
from .seven_pins import ACCEPT, decision, response


NORMAL = w.Board()
BROKEN = w.Board(b_first=64)  # only 3 -> 5 is lost


def contacts(run, traces, board):
    """Re-resolve every sampled value from public enables, including across reloads."""
    job = run.job
    require(job.periods == (1,)*7 and board in (NORMAL, BROKEN) and
            job.wires == board.wires(), "Wrong wiring")
    fourth = job.phases[3].launch
    stride = 986
    require(run.fault == 0 and run.fault_from == fourth
            and run.action == (bytes(ACCEPT+6)+b"\1"+bytes(stride-ACCEPT-7)+b"\1"*stride+bytes(stride)),
            "Wrong intervention")
    outputs = [tr.column(16, True) for tr in traces]
    outputs[0][fourth:] = run.action

    def sink(i, j):
        # Only the marker to the reader has three ticks of flight.
        a = outputs[i]
        return bytes(3)+a[:-3] if (i, j) == (4, 6) else a

    for j, tr in enumerate(traces):
        require(tr.start == run.cold and tr.length == job.length, "Wrong length")
        require(tr.records[4::bank.FIELDS] == b"\1"+bytes(run.cold+job.length-1), "Unexpected reset")
        require(not any(tr.records[15::bank.FIELDS]) and not tr.column(16)[-1], "Leaked drive")
        # All chips must release before each reload. Check every intervening tick.
        start = 0
        for h in job.phases:
            stop = tr.start+h.launch
            for k in (14, 16):
                require(not any(tr.records[start*bank.FIELDS+k:stop*bank.FIELDS:bank.FIELDS]),
                        "Busy or driving during upload")
            start = tr.start+h.end-1
        a = map(any, zip(*(sink(i, j) for i in range(3)), strict=True))
        b = map(any, zip(*(sink(i, j) for i in range(3, 7)), strict=True))
        order = (b, a) if j == 6 or (j == 5 and board == NORMAL) else (a, b)
        raw = bytes(3-x-2*y for x, y in zip(*order, strict=True))
        match(j, "raw", tr.column(19), raw)


def port(tr, p, i, job):
    """Rebuild the expected commands from the two original assemblers and local input."""
    seq = len(job.images[i].words)+1
    frames = iter(p.frames)

    def read(t, op, **kw):
        nonlocal seq
        k, req, n = next(frames)
        require(k == t and req == command(seq, op, **kw) and n == (248 if op == Opcode.EXCHANGE0 else 245),
                f"Port {i} command {seq} changed")
        seq += 1
        return response(tr, t, req, n)

    logs = []
    for j, phase in enumerate(job.phases):
        q = phase.program
        t, tag = phase.launch, phase.tag
        generation = min(j+1, 3)
        require(tag == generation << 16 | (j+1), "Wrong session tag")
        if j in (1, 2):
            im = q.images()[i] if j == 1 else echo.resident(5)
            for k, word in enumerate(im.words):
                receipt = read(t-245*(len(im.words)+1-k), Opcode.WRITE, address=k, word=word)
                require(receipt.tag == job.phases[j-1].tag and not receipt.flags, "Stale image")
            commit = read(t-245, Opcode.COMMIT, count=len(im.words))
            require(commit.flags == Flags.VALID and commit.tag == tag-1, "Warm upload failed")
        if j < 2:
            count = job.x >> i & 1 if i < 6 else 1
        else:
            count = 1 if q.vote(i) else 2
        rs = [read(t, Opcode.START, expected_generation=generation, bit_count=count)]
        t += (2480, 2544, 245, 245, 245, 245)[j]
        if j >= 2 or i >= 5:
            rs.append(read(t, Opcode.EXCHANGE0, tag=tag))
            t += 248
        if j >= 2 or i == 6:
            rs.append(read(t, Opcode.EXCHANGE0, tag=tag, rx_ack=int(j < 2)))
            t += 248
        rs.append(read(t, Opcode.RELEASE, tag=tag))
        logs.append(rs)
    require(next(frames, None) is None, "Extra frame")
    return logs


def activity(tr, i, phase, held, busy):
    n = phase.end-phase.launch
    match(i, "pre-edge drive", tr.column(16, True)[phase.frames], levels((held,), n))
    match(i, "post-edge busy", tr.column(14)[phase.frames], levels((busy,), n))


def lookup(traces, logs, phase, x, broken):
    table = phase.program
    f = fold_pins.forecast(x, [0, 0, 0, 0, 3, 0], table.pitch)
    drives = fold_pins.drives(table, f)
    if broken:
        # All A transmitters have released by 448. The table sees 255 misses.
        require(max(f["stops"][:3]) <= 448, "Possible false trigger")
        f.update(begin=None, ticks=None, selected=None)
        drives[5], f["stops"][5] = 0, 704
    else:
        require(f["selected"] == (x | 1 if table.pitch == 28 else x), "Wrong address")
    for i, (tr, rs) in enumerate(zip(traces, logs, strict=True)):
        activity(tr, i, phase, drives[i], interval(ACCEPT, f["stops"][i]-ACCEPT))
        if i == 5:
            start, status, release = rs
            require(status.tag == phase.tag and status.retained and status.fault == broken and
                    not status.rx_valid, "Wrong table status")
            rs = [start, release]
        require(not any(r.fault for r in rs), "Unexpected fault")
        bits = bank.receipt(rs, phase.tag, rx=int(i == 6))
    actual = int(bits)
    require(actual == (traces[6].column(19)[phase.launch+f["sample"]] & 1) ==
            (1 if broken else table[f["selected"]]), "Wrong exported bit")
    return dict(pitch=table.pitch, table_fault=broken, rx=actual, answer=None if broken else actual, **f)


def vote(traces, logs, phase):
    e = phase.program
    answer = e.check()
    samples, stops, honest = [], [], []
    for i, (tr, rs) in enumerate(zip(traces, logs, strict=True)):
        actual = decision(rs, phase.tag)
        raw = tr.column(19)[phase.frames]
        pair = [raw[ACCEPT+k] for k in (6, 14)]
        require(actual == (pair[0] == 0) == (pair[1] == 0) == answer, "Lost the common decision")
        _, done, first = echo.forecast(5, e.vote(i), answer, answer, True)
        held = 0 if first is None else interval(ACCEPT+first, done-first)
        activity(tr, i, phase, held, interval(ACCEPT, done-1))
        samples.append(pair)
        honest.append(None if i == e.fault else actual)
        stops.append(done)
    return dict(mask=e.proposals, fault=e.fault, samples=samples, answer=answer, honest=honest,
                retained_after_accept=stops)


def inspect(run, traces, board=NORMAL):
    job = run.job
    require(len(traces) == 7 and job.images == w.TABLE.images() and run.cold == 9311, "Boot")
    ops = tuple(h.program for h in job.phases)
    require(ops == (w.TABLE, fold.Table(w.TABLE.word, 29), Election(job.x, low=5, probe=False),
                    Election(job.x, 0, "0000001", 5, False), Election(0, 0, "1", 5, False),
                    Election(127, 0, "0", 5, False)), "Unexpected program")
    contacts(run, traces, board)
    logs = [port(tr, p, i, job) for i, (tr, p) in enumerate(zip(traces, job.plans, strict=True))]
    rows = []
    end = 0
    for j, (h, rs) in enumerate(zip(job.phases, zip(*logs, strict=True), strict=True)):
        require(h.launch == end+(0, 9310, 980, 0, 0, 0)[j] and
                h.end-h.launch == (3221, 3285, 986, 986, 986, 986)[j], "Wrong calendar")
        row = (lookup(traces, rs, h, job.x, board == BROKEN) if j < 2 else vote(traces, rs, h))
        rows.append(dict(tag=h.tag, launch=h.launch+run.cold, end=h.end+run.cold, **row))
        end = h.end
    require(board == BROKEN or rows[1]["rx"] == rows[2]["answer"] == w.rule(job.x),
            "Specialization changed the answer")
    return dict(x=job.x, b_first=board.b_first, phases=rows, cost=job.budget(),
                sha256=parallel.identity(traces, job.periods))
