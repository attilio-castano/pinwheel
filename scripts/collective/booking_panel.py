"""A bank of guards listening to a single incoming calendar."""
from streaming_transport import Code
from streaming_wire_cases import require

from . import bank, booking, holds
from .booking_maps import Summary, summarize
from .booking_pins import EXAMPLE, distribute, images, levels, script
from .feedback_pins import START, export
from .lanes import TAG, inspect
from .programs import binary


def panel(runner, name, rows):
    """Guard j captures the effect on start j, with identical images and loads."""
    n, m = booking.shape(rows[0])
    p = booking.Plan(m)
    r, k = len(rows), p.stages
    cap = n+k-1
    anchor = START-1
    count = (n+1)*m
    budget = 2+n+cap//k
    source, guard = images(p, 1, True)
    words = [p.tx(row)[1:] for row in rows]
    require(all(len(word) == count for word in words), "Unequal input dimensions")
    ports = [source]*r+[guard]*k
    line = tuple(bank.Tap(i, 0) for i in range(r))
    wires = [((bank.Tap(r, 0),), ())]*r+[(line, ())]*k
    hosts = bank.plans(ports)
    bank.launch(hosts[:r], [count]*r, 0)
    for h, w in zip(hosts[:r], words, strict=True):
        script(h, w, p.symbol, True, overlap=True)
    origin = START+n*p.date
    for j, h in enumerate(hosts[r:]):
        at = anchor-(j+1)*p.scale-90
        require(at >= 0, "Initial stage would need more preamble")
        bank.launch([h], [budget], at)
        bank.close(h, TAG, origin+p.latest(cap)+1)
    length = max(h.end for h in hosts)
    traces, logs, result = bank.execute(runner, name, ports, wires, hosts, length, joined=True)

    for tr, log in zip(traces, logs, strict=True):
        inspect(log)
        require(all(q.valid and q.code == Code.ACCEPTED for q in log), "Command refused")
        require(len(tr.stops()) == 1, "Expected one completion")
    stops = tuple(tr.stops()[0] for tr in traces[r:])
    observed = Summary(tuple(p.read(cap, origin, t) for t in stops))
    days = booking.approvals(rows)
    require(observed == summarize(days) and observed(0) == booking.optimum(days), "Wrong map")

    for j, (tr, log) in enumerate(zip(traces[r:], logs[r:], strict=True)):
        bank.receipt(log, TAG)
        eligible = anchor-j*p.scale
        x, g, hits, finish = levels(p, 1, words, [0]*r, budget, length, eligible=eligible)
        require(hits[0] == eligible and finish == stops[j], "Launch or debit")
        require(x == bytes(z & 1 for z in tr.column(19)), "Wrong X")
        require(g == bytes(1-(z & 1) for z in tr.column(16, before=True)), "Wrong G")
    choices = booking.first(days)[1]
    rx = []
    for tr, log in zip(traces[:r], logs[:r], strict=True):
        require(tr.stops() == [START+count*p.symbol-1], "Provider stalled")
        response = export(log, count)
        require(response == binary(v & 1 for v in tr.column(19)[START:START+count*p.symbol:p.symbol]),
                "Unexpected RX capture")
        # Plan.selected skips a header and an initial date. The launch
        # here used idle instead, so prepend a single ignored placeholder.
        require(p.cross_check(n, "0"+response, observed(0)) == booking.bookings(choices, m),
                "RX differs from the stage-zero schedule")
        rx.append(response)
    result.update(rows=rows, tx=words, rx=rx, bits=count, guard_count=k, origin=origin, cap=cap,
                  stops=stops, values=observed.values, selected=choices, budget=budget,
                  wall=length+max(result["boot"]),
                  commands=sum(1+len(im.words)+len(q) for im, q in zip(ports, logs, strict=True)))
    return result


def booking_panel(runner):
    results = []
    panels = {}

    def send(name, rows):
        record = panel(runner, "panel-"+name, rows)
        panels[name] = Summary(record["values"])
        return record

    a, b = EXAMPLE[:11], EXAMPLE[11:]
    cancelled = a[:1]+("001",)+a[2:]
    permitted = ("001",)+b[1:]
    for name, days in (("a", a), ("b", b), ("cancel", cancelled), ("permit", permitted),
                       ("ab", a+b), ("early", cancelled+b), ("late", b+cancelled)):
        results.append(send(name, distribute(days, 2)))
    f, g, z, w = (panels[n] for n in ("a", "b", "cancel", "permit"))
    require(f.then(g) == panels["ab"] and z.then(g) == panels["early"] and
            g.then(z) == panels["late"], "Block composition")
    require(z.then(g)(0) == 14 and g.then(z)(0) == 15, "Order witness")
    require(g.values[:-1] == w.values[:-1] and f.then(g)(0) != f.then(w)(0), "Missing stage")
    target = panels["ab"]
    results.append(send("exact", distribute(tuple(target.compile()), 2)))
    results.append(send("short", distribute(tuple(target.shortest().compile()), 2)))
    require(panels["exact"] == panels["short"].shift(3) == target, "Compiler comparison")
    transient = Summary((2, 2, 4, 5, 6, 7, 8, 8, 8))
    for n in (2, 11, 23):
        target = transient if n == 2 else transient.shift(1)
        name = f"transient-{n}"
        results.append(send(name, distribute(tuple(target.compile(n)), 2)))
        require(panels[name] == target, "Wrong end of length interval")
    return results


def timed_holds(runner):
    """Compare exact denial pruning with public input and output offsets."""

    def send(name, k, word):
        original = tuple(holds.days(k, word))
        record = panel(runner, "holds-"+name, distribute(original, 2))
        vetoes = sum(day.count("0") for day in original)
        require(vetoes == holds.price(record["values"], len(original)), "Extra denial")
        record.update(vetoes=vetoes, days=original)
        return record

    results = []
    target = summarize(EXAMPLE)
    record = send("pruned", 5, holds.prune(5, holds.vetoes(target.compile())))
    require(record["values"] == target.values and record["vetoes"] == 3, "Pruning")
    results.append(record)

    hard = Summary((1, 1, 6, 6, 6))
    longer = hard.shift(1)
    record = send("turn", 5, holds.prune(5, holds.vetoes(longer.compile())))
    require(record["values"] == longer.values, "Missing turn")
    results.append(record)

    for name, target, waits in (
        ("hard", hard.values, (0, 2, 4)),
        ("sparse", (17, 17, 18, 19, 20), (0,)),
        ("regular", (17, 17, 18, 19, 20), (0, 2, 4)),
    ):
        wheel = holds.Wheel(5, waits)
        for kind, n in zip(("start", "both"), wheel.durations(), strict=True):
            program = wheel.build(target, n, both=kind == "both")
            record = send(name+"-"+kind, 5, program.word())
            require(program.decode(record["values"]) == target, "Phase translation")
            record.update(target=target, start_offset=program.start, output_offset=program.output,
                          holds=[(h.position, h.first, h.last) for h in program.holds])
            results.append(record)

    record = send("split", 7, holds.vetoes(("0110", "1001", "0110")))
    require(record["values"] == (2, 3, 5, 5, 6, 7, 7), "Split holds")
    results.append(record)
    return results
