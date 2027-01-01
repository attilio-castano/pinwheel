"""Four independent quad host ports with a fixed clock-by-clock schedule.

Each pin frame starts with one deselected sample. These are exactly the
245/248-clock transaction lengths used for the Lean schedules. Every
response is read in full and checked for framing, sequence and CRC.
"""
from dataclasses import dataclass

from pad_io import PadDrive
from streaming_transport import Opcode, bits_left, command, decode_response, require_accepted
from streaming_wire_cases import require
from .equality import compare_bus, reference
from .programs import binary, bits, compare_latch, compare_reader, compare_source
from .wires import IDLE, Network


def transaction(request):
    """Ordinary WRITEs, COMMIT, START and RELEASE cost 245. Allow 3 extra bulk clocks."""
    packet = request.packet
    frames = [IDLE]
    for k in reversed(range(44)):
        frames.extend(dict(csn=0, sck=i, mosi=(packet >> (4*k)) & 15) for i in (0, 1))
    gap = 53 if request.opcode in (Opcode.EXCHANGE0, Opcode.EXCHANGE32, Opcode.EXCHANGE64) else 50
    frames.extend([IDLE] * (1 + gap))
    frames.extend(dict(csn=0, sck=i, mosi=0) for _ in range(52) for i in (0, 1))
    frames.append(IDLE)
    return frames


def receive(request, samples):
    """Check READY at the cut before shifting out the first response nibble."""
    require(samples[-106]["ready"] and not samples[-1]["ready"], "Bad READY handshake")
    packet = 0
    for sample in samples[-104:-1:2]:
        packet = (packet << 4) | sample["miso"]
    result = require_accepted(decode_response(packet, request.sequence))
    require(not result.fault, "Unexpected engine fault")
    return result


def boot(chip, image, *, gap=0):
    """Install after reset and gap deselected clocks. The default inputs are low."""
    require(type(gap) is int and gap >= 0, "Bad boot gap")
    drive = PadDrive(levels=0, enabled=3)
    chip.tick(**IDLE, initialize=1, drive=drive)
    for _ in range(gap):
        chip.tick(**IDLE, drive=drive)
    upload = [command(i, Opcode.WRITE, address=i, word=w) for i, w in enumerate(image.words)]
    n = len(upload)
    upload.append(command(n, Opcode.COMMIT, count=n, idle_levels=image.idle_levels,
                          idle_enabled=image.idle_enabled))
    for request in upload:
        samples = [chip.tick(**p, drive=drive) for p in transaction(request)]
        result = receive(request, samples)
    require(result.generation == 1 and result.valid and result.transfer == 0, "Wrong cold image")
    return len(upload)


@dataclass
class Port:
    sequence: int

    def issue(self, opcode, **fields):
        request = command(self.sequence, opcode, **fields)
        self.sequence += 1
        return request


def parallel(network, *requests):
    traces = [transaction(q) if q is not None else [] for q in requests]
    samples = [[] for _ in traces]
    for k in range(max(map(len, traces))):
        replies = network.step(parallel=[f[k] if k < len(f) else IDLE for f in traces])
        for script, log, reply in zip(traces, samples, replies, strict=True):
            if k < len(script):
                log.append(reply)
    return [receive(q, log) if q is not None else None for q, log in zip(requests, samples, strict=True)]


def data(port, tag, value):
    opcode = Opcode.EXCHANGE32 if len(value) <= 32 else Opcode.EXCHANGE64
    return port.issue(opcode, tag=tag, data=bits_left(bits(value)))


def compare(network, ports, left, right, mode, index):
    start = min(network.edges)
    change = len(network.changes)
    stop = len(network.completions)
    n = len(left)
    require(0 < n == len(right) <= 64, "Invalid operands")
    a, b, c, d = ports
    tag = (1 << 16) + index + 1

    def begin(port, count):
        return port.issue(Opcode.START, expected_generation=1, bit_count=count)

    started = parallel(network, begin(a, n), begin(b, n), begin(c, 1), None)
    require(all(q.tag == tag and q.busy for q in started[:3]), "Missed initial start")
    entered = parallel(network, data(a, tag, left), data(b, tag, right), None, begin(d, 1))
    require(entered[3].tag == tag and entered[3].busy, "Reader failed to start")
    require(entered[0].tx_accepted == entered[1].tx_accepted == n, "Operands not accepted")

    # The first status exchange dispatches 90 clocks after its frame begins.
    # Wait only if a 493 + 90 dispatch would precede the last sender's halt.
    for _ in range(max(0, 337 + 4*n + 20 - 583)):
        network.step()
    final = parallel(network, *(port.issue(Opcode.EXCHANGE0, tag=tag, tx_offset=offset)
                                for port, offset in zip(ports, (n, n, 0, 0), strict=True)))
    delivered = min(network.edges) - start
    require(all(q.retained and not q.rx_queued and q.tag == tag for q in final), "Premature status")
    require(all(not q.rx_valid for q in final[:3]), "Unexpected helper RX")
    answer = binary(final[3].rx_bits)
    closing = parallel(network, *(p.issue(Opcode.RELEASE, tag=tag) for p in (a, b, c)),
                       d.issue(Opcode.EXCHANGE0, tag=tag, rx_ack=1))
    require(closing[3].retained and closing[3].rx_start == 1 and not closing[3].rx_valid,
            "Final acknowledgement failed")
    released = parallel(network, None, None, None, d.issue(Opcode.RELEASE, tag=tag))
    require(all(not q.busy and not q.retained and q.tag == tag for q in [*closing[:3], released[3]]),
            "Failed to release")

    changes = [(t - start, v[0], v[2]) for t, v in network.changes[change:]]
    launch = next(t for t, go, _ in changes if not go)
    require(launch == 337, f"Unexpected start {launch}")
    flags = [(t - launch, pair) for t, _, pair in changes if t >= launch]
    predicted, first, second, value = reference(left, right, 1, 2, mode)
    expected = {"eq": left == right, "lt": left < right, "le": left <= right}[mode]
    actual = [pair for (t, pair), (u, _) in zip(flags, flags[1:] + [(len(predicted), 0)])
              for _ in range(t, min(u, len(predicted)))]
    done = {i: t - start - launch for t, i in network.completions[stop:]}
    require(predicted == actual and answer == str(value) == str(int(expected)), "Comparison mismatch")
    require(done == {0: 4*n+19, 1: 4*n+19, 2: first+4, 3: second+7}, "Unexpected completion")
    return dict(a=left, b=right, rx=answer, launch=launch, done=done, request=second, notice=first,
                response=f"{final[3].packet:052x}", delivered=delivered, ticks=min(network.edges) - start)


def run(runner, mode, cases, *, label="parallel"):
    with runner(label + "-" + mode, 4, scripted=True) as (chips, _, report):
        images = [compare_source(1, 2, mode)] * 2 + [compare_latch(), compare_reader()]
        ports = [Port(boot(chip, image)) for chip, image in zip(chips, images, strict=True)]
        boot_edges = [chip.cycle for chip in chips]
        network = Network(chips, compare_bus)
        rows = [compare(network, ports, x, y, mode, i) for i, (x, y) in enumerate(cases)]
        report.update(cases=rows, programs=[im.words for im in images], mode=mode,
                      boot_edges=boot_edges, frame_counts=[p.sequence for p in ports])
    return report


def concurrent(runner):
    cases = [("10000000", "01111111"), ("01111111", "10000000"), ("10100101", "10100101"),
             ("0", "1"), ("1" * 32 + "0", "1" * 33), ("10" * 32, "10" * 32)]
    return [run(runner, mode, cases) for mode in ("lt", "eq", "le")]


def cold(runner):
    return [run(runner, mode, [(f"{x:08b}", f"{y:08b}")], label="cold")
            for mode, x, y in (("lt", 128, 127), ("eq", 165, 165), ("le", 127, 128))]
