"""Read an unknown B2 rule with three one-bit answers.

Every transition in the probe changes just one local request. The reader
never sees a timing value, grant, status decision, or program image.
"""
from collections import Counter
from dataclasses import replace
from random import Random

from streaming_wire_cases import require

from . import bank, dial, parallel, quiet as q, quiet_pins as pins
from .dial import DEFAULT, avoid, needs
from .showcase import BOOK, Directory


PROBES = ((3, 4), (3, 6), (3, 7))
NAMES = {"avoid(1)": avoid(1), "needs(1)": needs(1), "free": None,
         "avoid(0)": avoid(0), "needs(0)": needs(0)}


def identify(bits):
    return {"010": "avoid(1)", "100": "needs(1)", "000": "free",
            "001": "avoid(0)", "110": "needs(0)"}.get(bits)


def make(name, lag=2):
    require(name in NAMES, "Choose a B2 rule")
    program = DEFAULT.edit("B", 2, NAMES[name])
    return parallel.Run(q.series(PROBES, 2, BOOK, lag=lag, program=program))


def groups():
    yield "steady", 2, tuple(NAMES)
    yield "late", q.late_blocker, ("avoid(1)", "needs(1)")


def label(group, name):
    return f"dial-{group}-{DEFAULT.edit('B', 2, NAMES[name]).timing(8)}"


def transfers(net, name):
    """Relate the single-installation proofs to the actual STARTs in a series."""
    program = DEFAULT.edit("B", 2, NAMES[name])
    for j, (a, b) in enumerate(PROBES):
        one = q.install(a, b, 2, BOOK, program=program)
        require(one.images == net.images and one.length*3 == net.length and
                one.periods == net.periods, "Reload or pacing")
        for p, full in zip(one.plans, net.plans, strict=True):
            size = len(p.frames)
            require(len(full.frames) == size*3, "Changed command count")
            for (t, u, k), (x, v, m) in zip(p.frames, full.frames[j*size:(j+1)*size], strict=True):
                require((t+j*one.length, u.opcode, k) == (x, v.opcode, m), "Changed schedule")
                if not t:
                    require(u.payload == v.payload, "Different START operands")
        yield replace(one, wires=net.wires)


def segment(tr, j, length):
    head = tr.start + j*length
    return bank.Trace(tr.records[(head-1)*bank.FIELDS:(head+length)*bank.FIELDS], 1)


def read(traces, net):
    """Only accepted tagged exports from the reader enter the decoder."""
    receipts = traces[q.RX].responses(net.plans[q.RX])
    require(len(receipts) == 12 and not any(r.fault for r in receipts), "Bad reader response")
    return "".join(bank.receipt(receipts[4*j:4*j+4], q.TAG+j, rx=1) for j in range(3))


def inspect(run, traces, name):
    net = run.job
    bits = read(traces, net)
    actual = identify(bits)
    program = DEFAULT.edit("B", 2, NAMES[name])
    effective = program.effective(net.wires)
    require(actual is not None and NAMES[actual] == effective.b[2], "Wrong rule")
    # Inspect the private decisions, too, including after each RELEASE.
    logs = [tr.responses(p) for tr, p in zip(traces, net.plans, strict=True)]
    rows = []
    for j, one in enumerate(transfers(net, name)):
        out, inputs, row = pins.forecast(one, *PROBES[j], 2, BOOK, program=program)
        rows.append(row)
        for i, tr in enumerate(traces):
            size = len(one.plans[i].frames)
            log = logs[i][j*size:(j+1)*size]
            part = segment(tr, j, one.length)
            pins.inspect_port(i, part, out[i], inputs[i], log, q.TAG+j)
    return dict(name=name, bits=bits, identified=actual, rounds=rows, cost=net.budget(),
                trace=parallel.identity(traces, net.periods))


def compare_free(ordinary, slipped):
    """Test erasure at all pin outputs through upload, service and release.

    The serial uploads on B2 differ. Even the returned quad data, READY
    and BUSY in these three transfers coincide. Only the data inputs
    described by the affected tap should distinguish the executions.
    """
    changes = []
    for i, (a, b) in enumerate(zip(ordinary, slipped, strict=True)):
        require(a.start == b.start and a.length == b.length, "Different control schedule")
        for k in range(12, 17):
            require(a.records[k::bank.FIELDS] == b.records[k::bank.FIELDS], f"Output {k} differs on {i}")
        changes.extend((i, t) for t, (x, y) in enumerate(zip(a.column(19), b.column(19), strict=True))
                       if x != y)
    # The missing request, grant, and refusal on B1 each shift by a tick.
    step = ordinary[0].length//3
    require(changes == [(8, j*step+t+end) for j, t in enumerate((319, 328, 335))
                        for end in (0, 7)], "Expected six distinguishing raw inputs")
    return len(changes)


def identify_rules(runner):
    reports = []
    for group, lag, names in groups():
        for name in names:
            run = make(name, lag)
            net = run.job
            traces, _, report = bank.execute(runner, label(group, name), net.images, net.wires,
                                              net.plans, net.length, joined=True)
            row = inspect(run, traces, name)
            require(report["edges"] == row["cost"]["edges"] and
                    report["reference_sha256"] == row["trace"], "Changed trace ordering")
            report.update(series=row, rx_port=q.RX)
            reports.append(report)
    return reports


def sweep():
    """Vary inputs, both rule sets, all columns, question and every tap."""
    rng = Random(1305)
    results = Counter()

    def rules(bus):
        return tuple(rng.choice([None] + [f(i) for f in (needs, avoid)
                                          for i in dial.readable(bus, j)]) for j in range(6))

    for a in range(64):
        for b in range(64):
            program = dial.Program(rules(dial.A), rules(dial.B))
            args = a, b, rng.randrange(16), Directory(3, tuple(rng.randrange(8) for _ in range(7)))
            net = q.install(*args, program=program,
                            lag=lambda i, k, j: rng.randrange(5 if j < 12 and a%2 else 3))
            _, _, row = pins.forecast(net, *args, program=program)
            require(not row["faults"], "Unexpected timeout")
            results.update(checked=1, changed=row["grants"] != row["expected_grants"],
                           decision=row["answer"] != row["expected"])
    print(dict(results))


if __name__ == "__main__":
    sweep()
