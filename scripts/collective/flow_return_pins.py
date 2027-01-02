"""Replay fixed scripts and check a physical passage from one program into another."""
from dataclasses import asdict

from streaming_wire_cases import require

from . import bank, duplex_pins, flow_return_raw
from .final_pins import match
from .flow_date_pins import prefix_checks
from .flow_return import virtual
from .flow_return_install import install
from .lanes import TAG


def inspect(fixed, actual, contacts, traces, replies):
    for k, (b, r) in enumerate(zip(fixed.blocks, actual, strict=True)):
        part = slice(b.position, b.position+len(b.body.images))
        ports = []
        for tr, speed in zip(traces[part], b.body.periods, strict=True):
            trim = 2*b.shift//speed
            require(not any(tr.column(14)[:trim]) and not any(tr.column(16, True)[:trim]),
                    "Activity before the scheduled block")
            ports.append(bank.Trace(tr.records, tr.start+trim))

        if b.output is None:
            duplex_pins.inspect(b.body, r, ports, replies[part])
        else:
            p = b.output.source
            s = b.output.plan()
            taps = p.leaves(s)
            starts = {taps[i]: t-b.shift for (_, i), t in
                      zip(p.bindings, contacts[k].starts, strict=True)}
            prefix_checks(p, r, starts, b.body, s, ports, replies[part])

        if k:
            j = b.adapter
            c = contacts[k-1]
            tr = traces[j]
            bank.receipt(replies[j], TAG)
            require(tr.stops() == [c.match+6], f"Unexpected adapter stop {j}, {tr.stops()}")
            match(j, "adapter inputs", tr.column(19)[b.origin:b.origin+len(c.samples)], c.samples)
            pins = bytes(c.match+5)+b"\1\1"+bytes(tr.length-c.match-7)
            match(j, "adapter", tr.column(16, True), pins)


def trial(runner, name, link, reader, delays=(), *, wrong=False):
    p, policy = reader
    fixed = install(link, p, policy, delays)
    traces, replies, report = bank.execute(runner, "return-"+name, fixed.images, fixed.wires,
                                           fixed.plans, fixed.length, joined=True,
                                           periods=fixed.periods)
    price = fixed.budget()
    require(report["edges"] == price["edges"], "Wrong edge count")
    require(not any(r.fault for log in replies for r in log), "Protocol fault")

    actual, contacts = flow_return_raw.run(fixed)
    inspect(fixed, actual, contacts, traces, replies)

    predicted = link.choices()
    expected = int(policy[virtual(p, predicted[-1]).report().count])
    got = actual[-1].answer
    certified = all(d.valid(b.output) for d, b in zip(fixed.delays, fixed.blocks[:-1], strict=True))
    require((got != expected) == wrong and (not wrong or not certified), "Wrong control outcome")
    if certified:
        require(flow_return_raw.verify(fixed, actual, contacts) == predicted, "Logical mismatch")
    frames = [[(t, r.packet) for t, r, _ in plan.frames] for plan in fixed.plans]
    matches = [c.match for c in contacts]
    votes = [[r.bus[t+4]+2*r.bus[t+6] for t in range(0, 12*len(b.program.slots), 12)]
             for b, r in zip(fixed.blocks, actual, strict=True)]
    end = fixed.blocks[-1]
    report.update(rx_port=end.position+len(end.body.images)-1,
                  periods=fixed.periods, frames=frames, shifts=list(map(asdict, fixed.delays)),
                  policy=policy, choices=predicted, votes=votes, matches=matches,
                  starts=[c.starts for c in contacts], stops=[t.stops()[0] for t in traces],
                  expected=expected, answer=got, certified=certified, wrong=wrong,
                  sample=fixed.blocks[-1].origin+actual[-1].sample, **price)
    return report
