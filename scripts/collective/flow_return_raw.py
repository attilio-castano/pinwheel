"""Check the chain from pulses to votes, without using the oracle to drive it."""
from dataclasses import dataclass

from streaming_wire_cases import require

from . import duplex_raw
from .flow_return import virtual


@dataclass(frozen=True)
class Contact:
    """Date starts and match are absolute. extra and samples start at the first slot."""
    starts: tuple[int, ...]
    match: int
    extra: bytes
    samples: bytes


def accept(left, trace, block, tape, delay):
    """Use actual detector stops. Search both raw pins tick by tick."""
    port = left.output
    width = port.window.width
    starts = tuple(left.origin+trace.dates[i][1]+1 for _, i in port.source.bindings)
    line = bytearray(tape.close)
    for t, offset in zip(starts, delay.data, strict=True):
        at = t+offset-block.origin
        for k in range(max(at, 0), min(at+width, len(line))):
            line[k] = 1
    clock = bytes([1])*delay.clock+duplex_raw.sample(tape.strobe, tape.close, gate=True)
    samples = bytes(3-low-2*off for low, off in zip(line, clock[:tape.close], strict=True))
    hit = samples.find(2 if port.hit else 3, 0, 12*port.rows)
    require(hit >= 0, "No physical match in the address window")
    start = hit+5+delay.reply
    require(start+2 <= tape.close, "Adapter never released")
    extra = bytes(start)+b"\1\1"+bytes(tape.close-start-2)
    return Contact(starts, block.origin+hit, extra, samples)


def run(fixed):
    """Only the taps drive later programs. No answers from a reference scheduler."""
    traces = []
    contacts = []
    for k, block in enumerate(fixed.blocks):
        t = block.body.tape if block.output is None else block.output.source.tape
        extra = None
        if k:
            c = accept(fixed.blocks[k-1], traces[-1], block, t, fixed.delays[k-1])
            extra = c.extra
            contacts.append(c)
        traces.append(duplex_raw.simulate(t, extra=extra))
    return tuple(traces), tuple(contacts)


def compare(program, policy, slot, physical):
    """Remove the virtual participant when comparing grants and both bills.

    Its extra drain pulses could change the bus after the trailing blank.
    Compare every real site's complete trace plus the entire active bus.
    """
    p = virtual(program, slot)
    tape = p.split(policy)
    witness = duplex_raw.simulate(tape)
    report = p.check(tape, witness, policy)
    n = program.sites
    for field in ("private", "relay", "detector", "votes", "mute", "dates"):
        require(getattr(physical, field) == getattr(witness, field)[:n], f"Different {field}")
    require(physical.bus[:tape.period] == witness.bus[:tape.period], "Different vote or marker")
    for field in ("strobe", "select", "hits", "sample", "answer"):
        require(getattr(physical, field) == getattr(witness, field), f"Different {field}")
    return report


def verify(fixed, traces, contacts):
    """Check a valid delivery against the unmodified Flow semantics on all blocks."""
    slot = None
    picked = []
    for k, (b, r) in enumerate(zip(fixed.blocks, traces, strict=True)):
        policy = fixed.policy if b.output is None else "0"
        report = compare(b.program, policy, slot, r)
        if b.output is not None:
            port, delay = b.output, fixed.delays[k]
            require(delay.valid(port), "Outside the uniform timing contract")
            slot = port.select(report)
            target = fixed.blocks[k+1].origin+12*slot+delay.clock
            require(contacts[k].match == target, "Wrong first match")
            picked.append(slot)
    return tuple(picked)
