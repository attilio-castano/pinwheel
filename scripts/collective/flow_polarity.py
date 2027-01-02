"""Keep every comparison and change one global sign.

At width n the bottom n bits are data. Put the reference at bit n
and a temporary site at n+1. A mask k means test all ones on k.
None means an unconditional inversion. See collective-polarity.md.
"""

from streaming_wire_cases import require

from .flow import A, BOTH, Program, Pulse, Slot, Vote, natural
from .flow_register import load, mask, probe, rows, validate


def invert_on_silence(n, sources):
    """An n-bit data register and one temporary site initially ready."""
    require(natural(n) and n > 0 and natural(sources) and sources.bit_length() <= n,
            "Invalid polarity group")
    all_sites = mask(n+1)
    return Program(n+1, (
        Slot(b=Vote(sources, all_sites)),
        Pulse(b=Vote(1 << n), expire=A),
        Slot(a=Vote(all_sites, mask(n)), expire=BOTH),
    ))


def code(n, rows):
    """Priority list. A later matching row overrides earlier writes."""
    require(natural(n) and n > 0, "Invalid width")
    commands = []
    high = 1
    for k, y in rows:
        require(natural(k) and k.bit_length() <= n and natural(y) and y < 2, "Invalid row")
        if y != high:
            commands.append(None)
            high = y
        commands.append(k)
    if not high:
        commands.append(None)
    return tuple(commands)


def table(n, values):
    """The first bit varies slowest in Colors.rows. Entries are indexed by value."""
    require(natural(n) and n > 0, "Invalid width")
    validate(n, values)
    return code(n, ((k, values[k]) for k in rows(n)))


def reference(n, z, commands):
    """Load, run the commands, mark the result on RX and restore all bits."""
    require(natural(n) and n > 0 and natural(z) and z.bit_length() <= n,
            "Invalid relative data")
    anchor = 1 << n

    def pulses():
        yield load(n+1, n+2, anchor | z)
        for k in commands:
            require(k is None or natural(k) and k < anchor, "Invalid reference test")
            vote = 0 if k is None else anchor | k
            yield from invert_on_silence(n+1, vote).slots
        yield probe(n+1, n)
        yield from invert_on_silence(n+1, anchor).slots
    return Program(n+2, tuple(pulses()))
