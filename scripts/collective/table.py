"""A fresh two-input function per bit, supplied over the ordinary TX port.

Senders run at a quarter of the table and reader clock, in phase.
Their data select one of four consecutive bits without any program
updates. The same three pulled-up lines also run the six-clock family.
"""
from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_wire_cases import require
from .logic import resolve
from .programs import HALT, binary, bits
from .resident import check_loads
from .wires import Network, finish

PERIODS = (4, 4, 1, 1)
COLUMNS = (3, 1, 2, 0)  # 11, 01, 10, 00 at queue positions 0..3


def programs():
    def arm(mask, delay):
        return [Instruction("drive_wait", pins=Pins(enabled=mask), guard=Guard(1, 0)),
                Instruction("pulse", Cell(low_cycles=1, high_cycles=delay-2,
                                         low_enabled=mask, high_enabled=mask))]

    # B starts one slow clock earlier. X = A0 & A2 & B1. Y = B0 & A1.
    a = lower([*arm(2, 4), Instruction("stream", Cell(low_cycles=2, high_cycles=3,
               low_enabled=2, high_enabled=4, tx_enable_mode=True, transmit=True)), HALT],
              idle_enabled=2)
    b = lower([*arm(1, 3), Instruction("stream", Cell(low_cycles=2, high_cycles=3,
               high_enabled=2, tx_enable_mode=True, transmit=True)), HALT], idle_enabled=1)
    c = lower([Instruction("drive_wait", pins=Pins(), guard=Guard(2, 0)),
               Instruction("stream", Cell(low_cycles=1, high_cycles=2,
                           tx_enable_mode=True, transmit=True), Guard(1, 0)), HALT])
    d = lower([Instruction("pulse", Cell(low_cycles=3, high_cycles=4,
                                        low_enabled=1, high_enabled=1)),
               Instruction("stream", Cell(low_cycles=9, high_cycles=1, receive=True),
                           Guard(2, 2)), HALT])
    return a, b, c, d


def payload(tables):
    tables = tuple(tables)
    require(tables and all(type(t) is int and 0 <= t < 16 for t in tables), "Expected four-bit tables")
    return binary((t >> k) & 1 for t in tables for k in COLUMNS)


def output(left, right, tables):
    return binary((t >> (2*int(a) + int(b))) & 1
                  for t, a, b in zip(tables, left, right, strict=True))


def prediction(left, right, tables, phase, shift=0):
    """Raw levels at each edge. phase is the first A edge after G goes low.

    shift = -1 models B one tick early relative to A. At shift zero the
    four X hits within each active suffix are always five ticks apart.
    """
    require(0 < len(left) == len(right) == len(tables) <= 16, "Invalid preloaded frame")
    require(phase in range(4) and shift in (0, -1) and phase + shift >= 0, "Unsupported phase")
    origin = 33 + phase
    end = origin + 24*len(left)
    x, y = [1]*(end+6), [0]*(end+6)
    events, samples = [], []
    for j, (a, b) in enumerate(zip(bits(left), bits(right), strict=True)):
        s = origin + 24*j
        first = s + (8+shift if a else 4)
        sample = s + (12 if b else 20+shift)
        x[first:s+24] = [0]*(s+24-first)
        y[sample:s+24] = [1]*(s+24-sample)
        events.extend(first + 5*i for i in range(4))
        samples.append(sample)
    # B idles with Y low at the end of its last boundary. When B
    # leads A this can precede the return of A's low-phase mask.
    y[end+shift:end] = [0]*(-shift)
    # Before c[0], the reader holds G low through tick 8. While waiting
    # for each X event the bit is already live. One tick separates bits.
    g = [0]*9 + [1]*(len(x)-9)
    start = 9
    for event, value in zip(events, bits(payload(tables)), strict=True):
        g[start:event+5] = [int(value)]*(event+5-start)
        start = event+6
    done = [end+3, end-1+shift, events[-1]+5, samples[-1]+4]
    return list(zip(g, x, y, strict=True)), events, samples, done


def visit(network, loaded, left, right, tables, pause, *, wrong=False):
    start = min(network.edges)
    before = len(network.changes)
    stop = len(network.completions)
    phases = network.edges[:2]
    values = (left, right, payload(tables))
    senders = [image.submit(bits(v)) for image, v in zip(loaded[:3], values, strict=True)]
    for p, v in zip(senders, values, strict=True):
        p.pump()
        require(p.tx_accepted == len(v), "Operand not accepted")
    loaded[3].host.transport.idle(pause)
    reader = loaded[3].submit(bit_count=len(left))
    network.settle(3000)
    network.step()
    changes = [(t, v[0], v[2] & 1, v[3] >> 1) for t, v in network.changes[before:]]
    launch = next(t for t, go, _, _ in changes if not go)
    q, r = ((t-launch) % 4 for t in phases)
    require(r-q == (-1 if wrong else 0), "Unexpected phase relation")
    flags = [(t-launch, (g, x, y)) for t, g, x, y in changes if t >= launch]
    done = {i: t-launch for t, i in network.completions[stop:]}
    require(all(finish(p) == () for p in senders), "Unexpected sender RX")
    answer = binary(finish(reader))
    levels, events, samples, ends = prediction(left, right, tables, q, r-q)
    seen = [v for (t, v), (u, _) in zip(flags, flags[1:] + [(len(levels), None)])
            for _ in range(t, u)]
    require(seen == levels, f"Table waveform mismatch {flags}, phase {q}, shift {r-q}")
    require(done == dict(enumerate(ends)), f"Wrong completion {done} vs {ends}")
    require(answer == binary(seen[t][0] for t in samples), "Capture time mismatch")
    expected = output(left, right, tables)
    require((answer != expected) == wrong, f"Expected {expected}, got {answer}")
    return dict(a=left, b=right, tables=list(tables), tx=values[2], expected=expected, rx=answer,
                wrong=wrong, launch=launch-start, pause=pause, phase=q, shift=r-q, samples=samples,
                flags=flags, events=events, done=done, ticks=min(network.edges)-start)


def run(runner, label, frames, *, wrong=False):
    with runner(label, 4) as (chips, hosts, report):
        images = programs()
        loaded = [host.load(image) for host, image in zip(hosts, images, strict=True)]
        phases = (int(wrong), 0, 0, 0)
        network = Network(chips, resolve, periods=PERIODS, phases=phases)
        with network.connect(hosts):
            rows = [visit(network, loaded, *frame, wrong=wrong) for frame in frames]
        check_loads(images, hosts, rows)
        report.update(cases=rows, programs=[im.words for im in images], periods=PERIODS, phases=phases)
    return report


def changing_table(runner):
    # Each table gets every address. The cyclic sequence covers all
    # ordered pairs of adjacent addresses, including repeated addresses.
    code = "0010203112132233"
    frames = []
    for k in range(4):
        pairs = [int(q) ^ k for q in code]
        frames.append((binary(x >> 1 for x in pairs), binary(x & 1 for x in pairs), range(16), k))
    frames.extend([("0", "0", [0], 0), ("1", "1", [8], 1),
                   ("1010", "0110", [6, 8, 14, 9], 2)])
    report = run(runner, "changing-table", frames)
    require({r["phase"] for r in report["cases"]} == set(range(4)), "Missing launch phase")
    return report


def table_control(runner):
    return run(runner, "shifted-table", [("0", "0", [0], 0)], wrong=True)
