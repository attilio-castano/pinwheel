"""A delayed, private veto. All four programs cold-load in parallel.

O = offer TX and end strobe, N = need TX and final veto,
A = watches for an uncovered need, R = receives the verdict.
Only D crosses a party boundary. Timings are pre-edge clocks.
"""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_wire_cases import require

from .compatibility import BODY
from .programs import HALT, binary

BOOT = 1+6*245
DRAIN = 2*248+245


def wait(guard=Guard()):
    return Instruction("drive_wait", pins=Pins(), guard=guard)


def pulse(low, mask):
    return Instruction("pulse", Cell(low_cycles=low, high_enabled=mask))


def images(r, *, marker=True):
    def tx(invert):
        return Instruction("stream", Cell(low_enabled=1, high_cycles=2, transmit=True,
                           tx_enable_mode=True, tx_invert=invert))

    # Let E be the first clock after the final TX boundary.
    # O has one harmless extra wait before TX. Strobe at E+6,
    # then mask the later N pulses on D unconditionally at E+10.
    o = lower([wait(), tx(True), pulse(5, 2), pulse(1, 1), HALT])
    # Test V from E. Early answer pulses at E+6, late at E+10.
    n = lower([tx(False), wait(), wait(Guard(1, 0)), pulse(1, 2), HALT])
    # The last-low marker bridges the last clock before idle. The
    # same marker on entry happens well before any test of V.
    a = lower([wait(), wait(), wait(Guard(2, 0)),
               Instruction("stream", Cell(last_low_enabled=int(marker)), Guard(3, 3)),
               HALT], idle_enabled=1)
    rcv = lower([wait(), wait(), wait(),
                 Instruction("stream", Cell(receive=True), Guard(2, 0)), HALT])
    return (o, n, a, rcv)*r


def start_close(k):
    return BODY+4*k


def decision(k):
    return start_close(k)+6


def deadline(k):
    return start_close(k)+12


def cold(k):
    return BOOT+deadline(k)+DRAIN


def offers(roles):
    return binary("2" in col for col in roles.columns())


def word(row, trit):
    return binary(x == trit for x in row)


def common(union, answer):
    """The proposed entire shared transcript, including the idle deadline."""
    k = len(union)
    d = bytearray([1])*deadline(k)
    d[94:BODY] = bytes(BODY-94)
    for j, bit in enumerate(union):
        t = BODY+4*j
        d[t:t+4] = bytes([int(bit == "0")]*3+[0])
    d[decision(k)] = int(answer)
    d[decision(k)+4] = 0
    return d


@dataclass
class Wave:
    drives: list[bytearray]
    raw: list[bytearray]
    stopped: list[int]
    hits: list[int]
    line: bytearray


def ticks(roles, *, marker=True, first=True):
    """Find A and N wakeups from the raw pins. No source knows the answer."""
    k = roles.width
    size, end = deadline(k), start_close(k)
    drives = []
    hits = []
    stopped = []
    d = bytearray([1])*size
    d[94:BODY] = bytes(BODY-94)
    d[end+10] = 0
    for row in roles.items:
        o, n, a, r = (bytearray(size) for _ in range(4))
        o[94:end] = bytes([1])*(end-94)
        o[end+6], o[end+10] = 2, 1
        n[92:end] = bytes([1])*(end-92)
        for j, trit in enumerate(row):
            t = BODY+4*j
            o[t:t+3] = bytes([int(trit == "2")])*3
            n[t:t+3] = bytes([int(trit != "0")])*3
        d[94:end] = bytes(h & (not v) for h, v in zip(d[94:end], o[94:end], strict=True))
        drives.extend([o, n, a, r])

    # D and Y release at E. Every A has a match by E, before
    # the earliest N transmission, even on a miss-free input.
    for i in range(0, len(drives), 4):
        o, n, a, r = drives[i:i+4]
        a[(91 if first else 0):92] = bytes([1])*(1 if first else 92)
        if marker:
            a[98:100] = bytes([1, 1])
        hit = next(t for t in range(98, end+1) if d[t] and not n[t])
        hits.append(hit)
        held = hit+5-int(marker)
        a[held:] = bytes([1])*(size-held)
        poll = next(t for t in range(end, end+6) if a[t])
        n[poll+6] = 2
        d[poll+6] = 0
        stopped.extend([end+11, poll+7, hit+4, end+10])

    raw = []
    for i in range(0, len(drives), 4):
        o, n, a, r = drives[i:i+4]
        raw.extend([bytearray([3])*size,
                    bytearray(3-x for x in a),
                    bytearray(x + 2*int(not (y & 1)) for x, y in zip(d, n, strict=True)),
                    bytearray(x + 2*int(not (y & 2)) for x, y in zip(d, o, strict=True))])
    return Wave(drives, raw, stopped, hits, d)


def predict(roles, *, first=True):
    w = ticks(roles, first=first)
    union = offers(roles)
    require(w.line == common(union, roles.answer()), "Extra information or wrong answer on D")
    expected = []
    for row in roles.items:
        j = next((j for j, c in enumerate(row) if c == "0" and union[j] == "0"), roles.width)
        expected.append(BODY+4*j)
    require(w.hits == expected, "Wrong first event")
    return w
