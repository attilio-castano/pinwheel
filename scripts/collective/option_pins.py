"""Cold fixed-script experiment for two options, waivers and a first solution.

One approval line per option, renewed every eight ticks. Use the second
half of the first line for demand. The feedback bit z is a running OR.
"""
from streaming_ready_compile import Cell
from streaming_wire_cases import require

from . import bank, guard_array, options, veto_pins
from .booking_pins import script
from .context_pins import FIRST, STEP, masks
from .feedback_pins import START
from .guard_array import Detector, stream
from .lanes import TAG
from .programs import binary


def readers(p):
    """Fast TX first. Slow duplex ports by owner. Pad if needed for clocks or RX."""
    clocks = max(p.owners, (p.k+1)//2)
    extra = [5]*(clocks-p.owners)+[1]*p.k+[3]
    extra += [3]*max(0, p.lanes-p.owners-len(extra))
    it = iter(extra)
    slow = []
    for _ in range(p.owners):
        slow.append(5)
        slow.extend(next(it) for _ in range(p.k-1))
    return (None,)*p.lanes+tuple(slow+list(it))


def phases(rx):
    return tuple(None if lo is None else FIRST+lo-4 for lo in rx)


def words(p, rx):
    payload = p.transmit()
    return payload+("1"*p.n+"0",)*(len(rx)-len(payload))


def times(p):
    """Blank, group clamp start, outward clamp start and final boundary."""
    end = FIRST+STEP*p.n
    return end, end+4, end+6, end+6+4*(p.n+1)


def detectors(p):
    cold = Detector(FIRST-10, p.n+1, match=3)
    hot = Detector(FIRST-2, p.n+1, match=3)
    # 2k option gates, then k returning gates (one initial sink), then z copies.
    return (cold,)*(2*p.k)+(hot,)+(cold,)*(p.k-1+p.copies)


def layout(p, rx, witness, *, lag=0, skew=0):
    """Model delay from option guards to B or from a subsequent owner's data."""
    require(all(type(t) is int and 0 <= t <= 4 for t in (lag, skew)), "Delay range")
    tx = len(rx)
    ba = tx+2*p.k
    echo = ba+p.k
    clamp = echo+p.copies
    clocks = {lo: [j for j, v in enumerate(rx) if v == lo] for lo in (1, 3, 5)}

    def data(which, b):
        return tuple(bank.Tap(which*p.lanes+owner*p.k+b, 0, skew if owner else 0)
                     for owner in range(p.owners))

    def group(b):
        return (bank.Tap(clamp+b//3, b % 3), bank.Tap(clocks[5][b//2], 1+b % 2),
                bank.Tap(tx+b, 0, lag), bank.Tap(tx+p.k+b, 0, lag),
                bank.Tap(echo+b//3, b % 3))

    def outward(v):
        return (bank.Tap(clamp+p.copies, v),
                bank.Tap(clocks[1][0], 1+v), bank.Tap(clocks[3][0], 1+v))

    clock = outward(0)
    z = outward(1)+tuple(bank.Tap(ba+b, 0) for b in range(p.k))

    def observe(i, lo):
        if witness:
            return data(1, (i-p.lanes) % p.k) if p.lanes <= i < 2*p.lanes else ()
        if lo == 5:
            return z
        if lo == 1:
            return group(clocks[1].index(i))
        return ()

    wires = [(observe(i, lo), ()) for i, lo in enumerate(rx)]
    wires.extend((clock, data(a, b)) for a in (0, 1) for b in range(p.k))
    wires.extend((group(b), data(0, b)) for b in range(p.k))
    wires.extend([(z, clock)]*p.copies)
    wires.extend([((), ())]*(p.copies+1))
    return wires, veto_pins.disconnected(wires)


def program(p, rx):
    ports = []
    for lo in rx:
        if lo is None:
            ports.append(stream(Cell(low_cycles=1, high_cycles=2, transmit=True, tx_enable_mode=True)))
        else:
            left, right = masks(lo)
            ports.append(stream(Cell(low_cycles=lo, high_cycles=7-lo, low_enabled=left,
                                     high_enabled=right, transmit=True, receive=True, tx_enable_mode=True)))
    guards = detectors(p)
    ports.extend(g.port() for g in guards)
    ports.extend([stream(Cell(low_cycles=2, high_cycles=1, low_enabled=7))]*(p.copies+1))
    hosts = bank.plans(ports)
    tx = len(rx)
    packets = words(p, rx)
    bank.launch(hosts[:tx], list(map(len, packets)), 0)
    for h, lo, data in zip(hosts[:tx], rx, packets, strict=True):
        script(h, data, 4 if lo is None else STEP, lo is not None, overlap=True)
        h.frames = [(t+FIRST-1-START, req, n) for t, req, n in h.frames]
    _, b, a, last = times(p)
    for h, g in zip(hosts[tx:tx+len(guards)], guards, strict=True):
        bank.launch([h], [g.cells], g.f-90)
        bank.close(h, TAG, last+8)
    for h, start in zip(hosts[tx+len(guards):], [b]*p.copies+[a], strict=True):
        bank.launch([h], [p.n+1], start-92)
        bank.close(h, TAG, last+8)
    return ports, hosts


def predicted(p, rx, wires, length):
    """Independently derive the externally driven enables and detect pulses."""
    start = FIRST-1
    sources = []
    for lo, data in zip(rx, words(p, rx), strict=True):
        w = bytearray(length)
        step = 4 if lo is None else STEP
        left, right = (0, 0) if lo is None else masks(lo)
        low = lo or 1
        at = start-START+92
        w[at:start] = bytes([left])*(start-at)
        for j, x in enumerate(data):
            bit = int(x == "0")
            t = start+step*j
            w[t:t+step] = bytes([left+bit]*low+[right+bit]*(step-1-low)+[left])
        sources.append(w)

    end, b, a, last = times(p)
    sinks, done = [], []
    for begin in [b]*p.copies+[a]:
        v = bytearray(length)
        stop = begin+4*(p.n+1)
        v[begin:stop+1] = bytes([7, 7, 7, 0])*(p.n+1)+bytes([7])
        sinks.append(v)
        done.append(stop)
    waves, events, falls, replies = guard_array.predict(
        wires, length, sources, detectors(p), sinks, phases(rx), STEP, p.n+1, last)
    return waves, events, [end+6]*len(rx)+falls+done, replies


def schedule(p, history):
    """Expected matches from the problem algebra, then the half-rate clocks."""
    end = times(p)[0]

    def drain(data, offset):
        require(len(data) <= p.n, "No clearing credit")
        return data+[end+offset+4*j for j in range(p.n+1-len(data))]

    for b in range(2*p.k):
        yield drain([FIRST+STEP*j for j, (_, yes, _, _) in enumerate(history) if yes[b]], 9)
    for b in range(p.k):
        yield drain([FIRST+4+STEP*j for j, (_, _, _, block) in enumerate(history) if block[b]], 7)
    for _ in range(p.copies):
        yield drain([FIRST+STEP*j for j, (z, *_) in enumerate(history) if z], 9)


def expected(p, rx, witness, history):
    """Read returned pin sinks, where high is 0. Low-duration one sees the prior row."""
    group = 0
    for i, lo in enumerate(rx):
        if lo is None:
            yield None
        elif witness and i < 2*p.lanes:
            b = (i-p.lanes) % p.k
            low = binary(not yes[p.k+b] for _, yes, _, _ in history)
            yield "0"+low[:-1] if lo == 1 else low
        elif not witness and lo == 5:
            yield binary(not z for z, *_ in history)
        elif not witness and lo == 1:
            yield "1"+binary(row[group] for _, _, row, _ in history[:-1])
            group += 1
        else:
            yield "0"*(p.n+1)


def decode(n, k, owners, rx, witness, replies, stops):
    """One independent decoder per owner. No source grants or model states."""
    base = k*owners
    end = FIRST+STEP*n
    if witness:
        # A single observed fall suffices. Multiple guards duplicate this timestamp.
        j, mod = divmod(stops[len(rx)+3*k]-(end+13), 4)
        require(0 <= j <= n and not mod, "Invalid completion time")
    for owner in range(owners):
        start = base+owner*k
        if witness:
            word = None if j == n else binary(replies[i][j+(rx[i] == 1)] == "0"
                                              for i in range(start, start+k))
            yield j, word
        else:
            response = replies[start]
            count = response.count("1")
            require(count and response == "1"*count+"0"*(n+1-count), "Lost prefix")
            yield count-1, None


def trial(runner, name, p, *, witness=False, wrong=None, **delays):
    rx = readers(p)
    wires, nets = layout(p, rx, witness, **delays)
    ports, hosts = program(p, rx)
    history = p.history()
    matches = list(schedule(p, history))
    want = tuple(expected(p, rx, witness, history))
    first = next(iter(p.answers()), p.n)
    waves, events, stops, replies = predicted(p, rx, wires, max(h.end for h in hosts))
    if wrong is None:
        require(events == matches and replies == want, "Incorrect gates or samples")
        echo = len(rx)+3*p.k
        require(stops[echo:echo+p.copies] == [times(p)[0]+13+4*first]*p.copies,
                "Incorrect feedback completion time")
    else:
        require((events, replies) == wrong, "Control did not give the expected trace")
    packets = words(p, rx)
    report = guard_array.check(runner, name, ports, wires, hosts, phases(rx), STEP, p.n+1,
                               waves, stops, replies, send_counts=tuple(map(len, packets)))
    answer = tuple(decode(p.n, p.k, p.owners, rx, witness, report["live"], report["stops"]))
    require(len(set(answer)) == 1, "Owners disagree")
    j, word = answer[0]
    if wrong is None:
        require(j == first, "Different common window")
        if witness and j < p.n:
            require(p.check(j, word), "Invalid implementation")
    else:
        require(j != first, "Control did not change the answer")
    end = times(p)[0]
    report.update(witness=witness, read=rx, nets=nets, tx=len(rx), k=p.k, owners=p.owners,
                  n=p.n, delay=delays, words=packets, tx_bits=sum(map(len, packets)),
                  expected=p.answers(), observed=answer, matches=events,
                  last_sample=end+1+max(report["boot"]), echo=stops[len(rx)+3*p.k]+max(report["boot"]))
    return report


def option_start(runner):
    return [trial(runner, "option-start", options.singleton(1, 1))]


def option_sweep(runner):
    answer = []
    for win, name in ((False, "miss"), (True, "hit")):
        p = options.example(win=win)
        require(p.answers() == ((options.TARGET,) if win else ()), "Unexpected solution")
        require(all(len(options.Program((rows,)).answers()) == p.n for rows in p.offers),
                "A private table ruled out a window")
        answer.append(trial(runner, "option-"+name, p))
    a, b = answer
    require(all(a[k] == b[k] for k in ("programs", "nets", "read", "last_sample", "wall",
                                      "tx_bits", "commands")), "Reconfigured")
    require(sum(x != y for x, y in zip("".join(a["words"]), "".join(b["words"]), strict=True)) == 1,
            "Changed more than one bit")
    return answer


def option_plans(runner):
    results = []
    for earlier, name in ((False, "plan"), (True, "prior")):
        p = options.example(win=True, earlier=earlier)
        ans = (options.EARLY, options.TARGET) if earlier else (options.TARGET,)
        require(p.answers() == ans, "Witness test")
        results.append(trial(runner, "option-"+name, p, witness=True))
    late, prior = results
    require(all(late[key] == prior[key] for key in ("read", "programs", "live", "packets", "wall")),
            "Witness readout differs in more than the timestamps")
    require(late["echo"]-prior["echo"] == 4*(options.TARGET-options.EARLY),
            "Wrong timing displacement")
    require(late["observed"][0][1] == "10101000" and prior["observed"][0][1] == "10010001",
            "Wrong preference on ties")
    return results


def option_controls(runner):
    p = options.singleton(1, 1)
    return [
        trial(runner, "option-skew", options.singleton(0, options.WAIVE), skew=1),
        trial(runner, "option-lag", p, lag=1, wrong=(
            [[352, 369], [369, 373], [356, 367], [369, 373]],
            (None, None, "11", "11", "11", "00"))),
        trial(runner, "option-tie", options.singleton(3, 3), witness=True),
    ]
