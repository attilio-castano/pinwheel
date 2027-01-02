"""Check the quiet repair from the uploaded words and physical taps.

Bit t in a line means a level at pre-edge time t. A drive bit means sink,
a raw bit means released. The address and answers are outputs of the check.
"""
from dataclasses import dataclass
from functools import lru_cache

from streaming_ready_compile import decode
from streaming_transport import Opcode, command
from streaming_wire_cases import require

from . import bank, dial, parallel, quiet as q, showcase
from .final_pins import match
from .lanes import TAG


def interval(t, n):
    return ((1 << n)-1) << t


@lru_cache(256)
def rows(words):
    ops = tuple(map(decode, words))
    require(ops[-1] == q.HALT and sum(o.operation == "stream" for o in ops) == 1, "Bad program")
    for o in ops[:-1]:
        c = o.cell
        require(c and not (c.transmit or c.low_levels or c.high_levels or
                c.last_low_levels or c.last_high_levels or c.last_low_enabled or c.last_high_enabled),
                "Not a passive pulse or stream")
    return ops[:-1]


@dataclass(frozen=True)
class Output:
    drive: tuple[int, ...]
    hits: tuple[int, ...]
    rx: tuple[int, ...]
    stop: int  # last rising edge, BUSY falls just after it
    fault: bool = False


def local(words, count, raw):
    """Direct interval semantics of the subset used by the installer."""
    t = q.ACCEPT+2
    drives, hits, received = [0]*3, [], []

    def hold(mask, until):
        nonlocal t
        require(t <= until <= q.CLOSE, "Out of time")
        for i in range(3):
            if mask >> i & 1:
                drives[i] |= interval(t, until-t)
        t = until

    for op in rows(words):
        c = op.cell
        repeat = count if op.operation == "stream" else 1
        if not repeat:
            require(not any(d >> (t-1) & 1 for d in drives), "Skip requires a silent prefix")
            t += 1
            continue
        for _ in range(repeat):
            first = t+c.low_cycles-1
            hold(c.low_enabled, first+2)
            if g := op.guard:
                require(g.limit.budget, "Use a bounded guard")
                candidates = interval(first, g.limit.budget)
                for bit, value in enumerate(raw):
                    if g.mask >> bit & 1:
                        candidates &= value if g.expected >> bit & 1 else ~value
                if not candidates:
                    stop = first+g.limit.budget+2
                    hold(c.high_enabled, stop)
                    return Output(tuple(drives), tuple(hits), tuple(received), stop-1, True)
                hit = (candidates & -candidates).bit_length()-1
                hits.append(hit)
                hold(c.high_enabled, hit+3)
            else:
                hit = first-1
            if c.receive:
                received.append(raw[c.rx_input] >> hit & 1)
            hold(c.high_enabled, t+c.high_cycles)
        hold(c.low_enabled, t+1)
    return Output(tuple(drives), tuple(hits), tuple(received), t-1)


def resolve(drives, pair):
    def high(bus):
        low = 0
        for tap in bus:
            low |= drives[tap.chip][tap.pin] << tap.delay
        return ~low
    return tuple(high(bus) for bus in pair)


def start(plan):
    t, request, span = plan.frames[0]
    count = request.payload >> 96 & 65535
    require(t == 0 and span == 245 and request == command(request.sequence, Opcode.START,
            expected_generation=1, bit_count=count), "Wrong count or launch time")
    return count


def evaluate(net):
    """Make a candidate in port order, then require exact closure on every input.
    In particular the priority buses include the listener's own output.
    """
    drives = [(0, 0, 0)]*len(net.images)
    settings = [(image.words, start(plan), pair)
                for image, plan, pair in zip(net.images, net.plans, net.wires, strict=True)]
    for i, (words, count, pair) in enumerate(settings):
        drives[i] = local(words, count, resolve(drives, pair)).drive
    inputs = tuple(resolve(drives, pair) for pair in net.wires)
    out = tuple(local(words, count, raw)
                for (words, count, _), raw in zip(settings, inputs, strict=True))
    require(drives == [r.drive for r in out], "The cuts do not close into a connected history")
    return out, inputs


def forecast(net, a, b, mask, book, *, program=dial.DEFAULT):
    out, inputs = evaluate(net)
    reference = program.reference(a, b, mask, book)
    if program == dial.DEFAULT:
        require(reference == showcase.reference(a, b, mask, book), "Wrong baseline")
    expected_grants, choices, answer = reference
    # Read the real on-time votes independently of the final sample.
    grants = tuple(sum(1 << j for j in range(6)
                       if out[base+j].drive[0] >> (q.VOTE+q.SLOT*j) & 1) for base in (0, 6))
    gap, = out[q.GAP].hits
    sample, = out[q.RX].hits
    value, = out[q.RX].rx
    safe = all(t.delay <= 2 for pair in net.wires for net_input in pair for t in net_input)
    ask = tuple(r.hits[0] if r.hits else None for r in out[q.CREW:q.CREW+3])
    faults = tuple(i for i, r in enumerate(out) if r.fault)
    effective = None
    if dial.bounded(net.wires):
        active = program.effective(net.wires)
        actual, effective, value_at = active.reference(a, b, mask, book)
        job, crew = effective
        require(not safe or active == program, "An in-range tap erased a rule")
        require(grants == actual, "Different grants")
        require(not faults, "Timeout inside timing contract")
        for i in range(12):
            j = i % 6
            enable = q.VOTE + q.SLOT*j - 2
            displacement = (out[i].drive[0] & -out[i].drive[0]).bit_length()-1-enable
            request = (a, b)[i//6] >> j & 1
            granted = grants[i//6] >> j & 1
            legal = (-9,) if not request else (0,) if granted else (5, 6, 7)
            require(displacement in legal, f"Wrong vote time at port {i}")
        require(0 <= gap-(q.VOTE+q.SLOT*job) <= 2, "Incorrect vacancy")
        for i, hit in enumerate(ask):
            use = book.eligible[job] >> i & 1
            target = gap+5 if use else q.CHOOSE+7*q.SLOT
            require(0 <= hit-target <= 2, "Wrong responders")
        lead = gap+10+q.STEP*crew
        require(0 <= sample-lead <= (4 if crew < 3 else 2) and value == value_at, "Bad selection")
    observed = divmod((sample-q.SAMPLE)//q.STEP, 4)
    require(effective is None or observed == effective, "Cannot read both addresses from time")
    return out, inputs, dict(grants=grants, expected_grants=expected_grants,
                             choices=choices, expected=answer, observed=observed,
                             vacancy=gap, contacts=ask, sample=sample, answer=value,
                             certified=safe, faults=faults)


def levels(bus, length):
    return bytes(sum(((x >> t) & 1) << b for b, x in enumerate(bus)) for t in range(length))


def inspect_port(i, tr, result, raw, responses, tag):
    require(not any(r.fault for r in responses), f"Unexpected fault flag at port {i}")
    rx = bank.receipt(responses, tag, rx=int(i == q.RX))
    require(tuple(map(int, rx)) == result.rx, f"Wrong RX at port {i}")
    match(i, "raw", tr.column(19), levels(raw, tr.length))
    match(i, "drive", tr.column(16, True), levels(result.drive, tr.length))
    match(i, "busy", tr.column(14), levels((interval(q.ACCEPT, result.stop-q.ACCEPT),), tr.length))
    require(not any(tr.column(15)) and not tr.column(16)[-1], "Unexpected pin levels")
    for k, v in ((5, 1), (6, 0), (7, 0)):
        require(tr.column(k)[245:q.CLOSE] == bytes([v])*(q.CLOSE-245), "Host activity")
    require(not any(tr.column(16, True)[:245]), "Action during START upload")
    return rx


def inspect(net, traces, a, b, mask, book, *, program=dial.DEFAULT):
    out, inputs, report = forecast(net, a, b, mask, book, program=program)
    for i, (tr, result, raw, plan) in enumerate(zip(traces, out, inputs, net.plans, strict=True)):
        responses = tr.responses(plan)
        inspect_port(i, tr, result, raw, responses, TAG)
    return dict(trace=parallel.identity(traces, net.periods), cost=net.budget(),
                masks=(a, b, mask), table=book.eligible, **report)
