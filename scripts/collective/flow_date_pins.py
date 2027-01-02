"""Compare a connected installation with a raw-tick model and a date expression.

The only external output is one active-low RX bit. All charges, labels,
intermediate pulse edges and stop dates are observations for verification.
"""
from streaming_wire_cases import require

from . import bank, parallel, script_pins
from .checks import match
from .flow_date_clock import replay
from .flow_date_install import install
from .slots import ACCEPT, TAG


def wave_at(s, unit, start, length, pad=0):
    """Independent pulse intervals, without decoding masks from the image."""
    out = bytearray(length)
    for i, delta in enumerate(s.units[unit].offsets):
        left = start+delta*s.clock.step
        for t in range(left, left+s.clock.width):
            out[t] |= 1 << (pad+i)
    return out


def prefix_checks(source, reference, starts, p, s, traces, replies):
    """Use the old duplex checks, with no meter and one extra detector pulse."""
    from .arbitration_pins import combine
    from .duplex_install import ORIGIN
    from .duplex_raw import motion

    q = source.program.sites
    base = q+2
    through = p.release
    t = source.tape
    words = [t.private(i) for i in range(q)]+[t.strobe, t.marker]
    publish = {tap.chip: i for i, tap in p.provided}
    for i in range(len(p.images)):
        tr, log = traces[i], replies[i]
        pins = tr.column(16, True)
        if i < base:
            bank.receipt(log, TAG, tx=len(words[i]))
            at = 2*(ORIGIN+(i == q+1))
            stop = at+4*len(words[i])-1
            wave = motion(words[i], i == q)+bytes([int(i != q)])*(tr.length-stop-1)
            match(i, "TX", pins[at:], wave)
        else:
            bank.receipt(log, TAG)
            k = (i-base) % q
            y = bytes(x | z for x, z in zip(reference.private[k], reference.detector[k], strict=True))
            if i < base+q:
                wave, other, col = reference.relay[k], reference.strobe, 0
            else:
                wave, other, col = reference.detector[k], reference.bus, 1
            stop = ORIGIN+reference.dates[k][col]
            match(i, "contacts", tr.column(19)[ORIGIN:through], combine(y, other))
            after = bytearray(wave)+bytes(tr.length-through)
            if i in publish:
                j = publish[i]
                at = starts[j]
                require(at == stop+1, "Unaligned pulse")
                after[at-ORIGIN:] = wave_at(s, j, 0, tr.length-at, 1)
                stop += s.duration(j)
            match(i, "guard", pins[ORIGIN:], after)
        require(tr.stops() == [stop], f"Prefix {i} stops {tr.stops()} vs {stop}")


def line(s, edges, length, start, lag):
    """Resolve the scheduled taps independently of bank.connected."""
    width = s.clock.width
    high = bytearray([3])*length
    for key in edges:
        lo = start[key[0]]+s.send_after(key)+lag[key]
        if lo < length:
            high[lo:lo+width] = bytes([2])*min(width, length-lo)
    return high


def trial(runner, name, s, values, delays=(), *, source=None, wrong=False):
    """Run the fixed frames, then check all contacts and logical answers.

    wrong=True requires a control beyond the guaranteed timing range
    which silently returns the wrong bit. Transport failure is never OK.
    """
    fixed = install(s, values, delays, source=source)
    traces, replies, report = bank.execute(runner, "date-"+name, fixed.images, fixed.wires,
                                           fixed.plans, fixed.length, joined=True,
                                           periods=fixed.periods)
    return inspect(fixed, traces, source=source, wrong=wrong, evidence=(replies, report))


def inspect(fixed, traces, *, source=None, wrong=False, evidence=None):
    """Use the same tick and expression oracles after either independent backend."""
    s = fixed.schedule
    price = fixed.budget()
    require(len(traces) == len(fixed.images) and
            sum(tr.start+tr.length for tr in traces) == price["edges"], "Unexpected trace size")
    require(bool(fixed.prefix.images) == (source is not None), "Missing or extra split program")
    if evidence is None:
        replies = [tr.responses(plan) for tr, plan in zip(traces, fixed.plans, strict=True)]
        report = dict(trace=parallel.identity(traces, fixed.periods),
                      programs=[im.words for im in fixed.images], boot=[tr.start for tr in traces],
                      packets=[[f"{r.packet:052x}" for r in log] for log in replies])
    else:
        replies, report = evidence
        require(report["edges"] == price["edges"], "Unexpected reference size")
    if s.preload:
        require(tuple(map(bank.start, fixed.plans)) == fixed.counts+(1,), "Wrong local counts")
        for i, tr in enumerate(traces):
            tr.quiet(fixed.release)
            stops = tr.stops()
            require(len(stops) == 1 and stops[0] > ACCEPT, f"Unexpected stop at port {i}")
            stop = stops[0]
            busy = bytes(ACCEPT)+bytes([1])*(stop-ACCEPT)+bytes(tr.length-stop)
            match(i, "busy", tr.column(14), busy)
    for i, log in enumerate(replies):
        require(not any(r.fault for r in log), f"Fault on {i}")

    inputs, external = dict(fixed.inputs), {}
    if source is not None:
        trace, bills, labels, external = source.reference(s)
        inputs.update(labels)
        report.update(holds=bills.holds, offers=bills.offers, votes=bills.votes, dates=trace.dates)
    lag = s.shifts(fixed.delays)
    r = replay(s, fixed.counts, lag, external=external)
    if source is not None:
        prefix_checks(source, trace, r.start, fixed.prefix, s, traces, replies)
    w = s.clock.width
    for i, (unit, tap, t) in enumerate(zip(s.units, fixed.outputs, r.start, strict=True)):
        j = tap.chip
        if i in external:
            continue
        tr = traces[j]
        bank.receipt(replies[j], TAG)
        stop = t+s.duration(i)-1
        require(tr.stops() == [stop], f"Port {j} stops {tr.stops()} vs {stop}")
        wave = wave_at(s, i, t, tr.length)
        match(j, "date", tr.column(16, True), wave)
        match(j, "line", tr.column(19), line(s, unit.inputs, tr.length, r.start, lag))

    out = traces[-1]
    rx = int(bank.receipt(replies[-1], TAG, rx=1))
    wire = line(s, ((len(s.units)-1, 0),), out.length, r.start, lag)
    match(-1, "output", out.column(19), wire)
    require(not any(out.column(16, True)) and out.stops() == [s.sample+4] and
            rx == r.result == wire[s.sample] & 1, f"Unexpected RX bit or stop {rx}, {out.stops()}")
    offset = len(fixed.prefix.images)
    tail = zip(fixed.scripts, traces[offset:], fixed.plans[offset:], strict=True)
    for j, (script, tr, plan) in enumerate(tail, offset):
        launch, request, _ = plan.frames[0]
        script_pins.unserviced(j, script, tr, request.payload >> 96 & 65535,
                               str(rx) if j == len(traces)-1 else "", origin=launch+ACCEPT)
    logical = s.layout.evaluate(inputs)
    expected = int(logical[-1] != s.target)
    certified = s.certified(lag)
    require((rx != expected) == wrong and (not wrong or not certified), "Wrong control outcome")
    if certified:
        r.check(s, inputs, lag)
    frames = [[(t, req.packet) for t, req, _ in plan.frames] for plan in fixed.plans]
    report.update(rx_port=len(traces)-1,
                  periods=fixed.periods, target=s.target, inputs=inputs, logical=logical,
                  certified=certified, shifts=list(lag.values()), width=w, period=s.clock.period,
                  origins=[s.origin(i) for i in range(len(s.units))],
                  offsets=[u.offsets for u in s.units], taps=[u.inputs for u in s.units],
                  counts=fixed.counts, starts=r.start, frames=frames,
                  stops=[tr.stops()[0] for tr in traces], answer=rx, expected=expected,
                  wrong=wrong, **price)
    return report
