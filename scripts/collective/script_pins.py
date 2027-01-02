"""Check the Flow source against public observations of a serial session.

A common zero of time works for a cold start and for a change of program.
For serviced transfers the observed, admitted bulk exchanges give the
credit calendar. This checks the effects of service, not its feasibility.
"""
from dataclasses import asdict

from streaming_transport import Opcode, command, decode_request, decode_response, require_accepted

from .bank import FIELDS, Trace
from .checks import match, require
from .slots import ACCEPT
from .toolchain import save


def compare(name, run, trace, rx):
    """The first row is the edge accepting START. Include the old pins there."""
    n = run.retained
    require(trace.start > 0 and trace.length > n, f"Short trace for {name}")
    require(run.rx == rx, f"Wrong RX string for {name}")
    match(name, "busy", trace.column(14)[:n], b"\1"*(n-1)+b"\0")
    levels, enabled = (trace.column(i, True)[:n+1] for i in (15, 16))
    for t, (pins, v, e) in enumerate(zip(run.pins(), levels, enabled, strict=True)):
        require(not v & ~e and e < 8, f"Unexpected pad levels on {name} at +{t}")
        actual = "".join(str(v >> i & 1) if e >> i & 1 else "-" for i in range(3)).rstrip("-")
        require(actual == pins, f"{name} at +{t} shows {actual!r}, expected {pins!r}")


def unserviced(name, script, trace, count, rx="", *, outcome="completed", origin=ACCEPT):
    """Cold simultaneous start. No credit events between START and retention."""
    tr = Trace(trace.records, trace.start+origin)
    run = script.trace(count, tr.column(19))
    require(run.outcome == outcome, f"Source outcome {run.outcome} on {name}, expected {outcome}")
    compare(name, run, tr, rx)
    return run


def frames(records):
    """Ordinary single-clock quad frames. Index by delivery, not by reply."""
    require(len(records) % FIELDS == 0, "Incomplete public pin record")
    csn, sck, tx, rx = (records[k::FIELDS] for k in (5, 6, 7, 12))

    def packet(pins, start, stop):
        n = 0
        for digit in pins[start+1:stop:2]:
            n = (n << 4) | digit
        return n

    req = None
    for i, level in enumerate(csn):
        if level or (i and not csn[i-1]):
            continue
        j = csn.index(1, i)
        width = 44 if req is None else 52
        require(sck[i:j] == bytes([0, 1])*width, "Expected ordinary quad timing")
        if req is None:
            req = decode_request(packet(tx, i, j))
            delivery = j+1
        else:
            reply = require_accepted(decode_response(packet(rx, i, j), req.sequence))
            yield delivery, req, reply
            req = None
    require(req is None, "Missing response")


def series(records, scripts):
    """One WRITE sequence, COMMIT, START, service and RELEASE per script."""
    events = iter(frames(records))
    results, before = [], ""

    def take(i, operation):
        frame = next(events, None)
        require(frame is not None, f"Missing {operation} for script {i}")
        return frame

    for i, script in enumerate(scripts):
        image = script.compile()
        for j, word in enumerate(image.words):
            _, req, _ = take(i, f"WRITE {j}")
            require(req == command(req.sequence, Opcode.WRITE, address=j, word=word),
                    f"Bad upload for script {i}, word {j}")
        _, req, _ = take(i, "COMMIT")
        require(req == command(req.sequence, Opcode.COMMIT, count=len(image.words),
                               idle_levels=image.idle_levels, idle_enabled=image.idle_enabled),
                f"Different COMMIT for script {i}")
        start, req, owner = take(i, "START")
        require(req.opcode == Opcode.START and owner.busy, "Expected START")
        count = req.payload >> 96 & 65535
        ready, tx, rx = {}, "", ""

        def credit(bit, time):
            ready[bit] = max(time, ready.get(bit, 0))

        for end, req, res in events:
            require(res.tag == owner.tag and not res.fault, "Wrong owner or failed transfer")
            if req.opcode == Opcode.RELEASE:
                break
            require(req.opcode in (Opcode.EXCHANGE0, Opcode.EXCHANGE32, Opcode.EXCHANGE64),
                    "Expected service or release")
            # Admitted in phase 1. The first push/pop is on the next
            # edge. The core can use the credit one edge after that.
            t = end-start+2
            width = 32*(int(req.opcode)-int(Opcode.EXCHANGE0))
            added = min(count-len(tx), width)
            require(req.payload >> 96 == owner.tag and req.payload >> 80 & 65535 == len(tx)
                    and req.payload >> 64 & 65535 == len(rx), "Unexpected service request")
            require(res.tx_accepted == len(tx)+added and res.rx_start == len(rx),
                    "Noncontiguous transfer")
            for j in range(0, added, 32):
                credit(len(tx)+j, t+j//32)
            tx += f"{req.payload & ((1 << 64)-1):064b}"[:added]
            if res.rx_valid and len(rx)+64 < count:
                # Two 32-bit queue entries. A pop frees the next chunk.
                credit(len(rx)+64, t)
            rx += "".join(str(int(bit)) for bit in res.rx_bits)
        else:
            raise RuntimeError("Missing release")

        trace = Trace(records[:end*FIELDS], start)
        run = script.trace(count, trace.column(19), tx=tx, ready=ready, before=before)
        require(run.outcome == "completed", "Source did not complete")
        compare(i, run, trace, rx)
        results.append(run)
        before = script.idle
    require(results and next(events, None) is None, "Different number of scripts")
    return results


def check_recording(path, scripts):
    """Write the actual service and timing only after the entire sequence agrees."""
    runs = series(path.read_bytes(), scripts)
    save(path.with_name(path.stem+"-calendar.json"), [asdict(run) for run in runs])
    return runs
