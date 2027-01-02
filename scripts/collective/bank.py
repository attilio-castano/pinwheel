"""Evaluate a clocked network in Lean, then replay the public pins in partitions.

The only stimuli supplied to Lean are upload words, an idle mask, a list of
connections and a fixed script on each quad host. The digital runs must
reproduce every returned byte. We also resolve all the public outputs again
from the completed per-chip traces and check every assumed input.
"""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
from functools import lru_cache
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

from pad_io import PadDrive
from streaming_ready_compile import validate_image
from streaming_transport import Code, Opcode, StreamRejected, bits_left, command
from streaming_wire_cases import require

from .correspondence import FIELDS as COLUMNS, ROOT, compare
from .programs import binary, bits
from .slots import FRAME, Port, Schedule, boot, receive, transaction

SCRIPT = ROOT / "scripts/CollectiveBank.lean"
LIBRARY = ROOT / "Pinwheel/Collective/Bank.lean"
SAMPLER = ROOT / "Pinwheel/Collective/BankPins.lean"
DECODER = ROOT / "Pinwheel/Collective/BankUnpack.lean"
FIELDS = len(COLUMNS)
ENV = dict(os.environ, LEAN_NUM_THREADS="1")


@dataclass(frozen=True)
class Tap:
    chip: int
    pin: int
    delay: int = 0

    def __post_init__(self):
        require(all(type(x) is int and x >= 0 for x in (self.chip, self.pin, self.delay))
                and self.pin < 3, "Invalid tap")


def plans(images):
    return [Schedule(Port(1+len(image.words))) for image in images]


def start(plan):
    t, request, span = plan.frames[0]
    count = request.payload >> 96 & 65535
    require(t == 0 and span == FRAME and request == command(request.sequence, Opcode.START,
            expected_generation=1, bit_count=count), "Wrong count or launch time")
    return count


def cards(net):
    return [[image.idle_levels, image.idle_enabled, start(plan), *image.words]
            for image, plan in zip(net.images, net.plans, strict=True)]


def wires(net):
    return [[[[t.chip, t.pin, t.delay] for t in line] for line in pair] for pair in net.wires]


def launch(plans, counts, start):
    for plan, n in zip(plans, counts, strict=True):
        plan.add(start, Opcode.START, expected_generation=1, bit_count=n)


def supply(plan, tag, start, word, period, *, skew=0):
    """Keep the first refill a few clocks ahead of a four-clock TX boundary."""
    require(period >= 4, "Unserviceable TX")
    for i in range(0, len(word), 64):
        tick = start+245+period*i-(4 if i else 0)+skew
        plan.add(tick, Opcode.EXCHANGE64, tag=tag, tx_offset=i,
                 data=bits_left(bits(word[i:i+64])))


def close(plan, tag, end, length=0, *, offset=0):
    """Retrieve up to two queued chunks after an input-independent deadline."""
    require(0 <= length <= 64, "RX exceeds the queue")
    tick = max(end, plan.end)
    for i in range(0, length, 32):
        plan.add(tick, Opcode.EXCHANGE0, tag=tag, tx_offset=offset, rx_ack=i)
        tick = plan.end
    if length:
        plan.add(tick, Opcode.EXCHANGE0, tag=tag, tx_offset=offset, rx_ack=length)
        tick = plan.end
    plan.add(tick, Opcode.RELEASE, tag=tag)


def receipt(log, tag, tx=0, rx=0):
    """All offers complete before the first RX export in this schedule."""
    require(log and all(q.tag == tag and q.valid and q.code == Code.ACCEPTED
            for q in log), "Owner mismatch or command refused")
    require(log[0].busy and not log[-1].busy and not log[-1].retained, "Did not release")
    offers = (tx+63)//64
    exports = (rx+31)//32
    require(len(log) == 2+offers+exports+int(bool(rx)), "Transaction count mismatch")
    for i, rsp in enumerate(log[1:1+offers]):
        require(rsp.tx_accepted == min(tx, 64*(i+1)) and not rsp.rx_valid, "TX credit")
    answer = []
    for i, rsp in enumerate(log[1+offers:1+offers+exports]):
        require(rsp.retained and rsp.rx_start == len(answer) and rsp.rx_valid == min(32, rx-32*i)
                and rsp.tx_accepted == tx, "RX window")
        answer.extend(rsp.rx_bits)
    if rx:
        ack = log[-2]
        require(ack.retained and ack.rx_start == rx and not ack.rx_valid and ack.tx_accepted == tx,
                "RX ack")
    return binary(answer)


def encode(plan, length):
    """ASCII 48..111 represents (CSN, SCK, MOSI[3:0]) over all clocks."""
    stream = bytearray([48+32])*length
    for start, req, n in plan.frames:
        require(0 <= start <= length-n, "Invalid schedule")
        stream[start:start+n] = bytes(48+32*f["csn"]+16*f["sck"]+f["mosi"]
                                      for f in transaction(req))
    return stream.decode("ascii")


def specification(image, pair, plan, length):
    validate_image(image)
    require(image.idle_levels == 0, "This network has passive highs")
    return dict(words=image.words, idle=image.idle_enabled,
                x=list(map(asdict, pair[0])), y=list(map(asdict, pair[1])), host=encode(plan, length))


def source_digests():
    return tuple(sha256(path.read_bytes()).hexdigest() for path in (LIBRARY, SAMPLER, DECODER))


@lru_cache
def build():
    before = source_digests()
    subprocess.run(["lake", "--no-cache", "build", "Pinwheel.Collective.Bank"],
                   cwd=ROOT, env=ENV, stdout=subprocess.PIPE, check=True, timeout=120)
    require(before == source_digests(), "Bank source changed during build")
    return before


def reference(specs):
    expected = build()
    require(expected == source_digests(), "Bank source changed since build")
    src = json.dumps(specs, sort_keys=True, separators=(",", ":")).encode()
    result = subprocess.run(["lake", "--no-cache", "env", "lean", "--run", str(SCRIPT)],
                            cwd=ROOT, env=ENV, input=src, stdout=subprocess.PIPE, timeout=900, check=True)
    require(expected == source_digests(), "Bank source changed during evaluation")
    return sha256(src).hexdigest(), result.stdout


def cold_size(words):
    return 1 + 245*(1+len(words))


def price(images, plans, periods, slow, length, release, tx, nets, *, rx=1):
    """Charge boot up to the longest image, excluding idle from active service."""
    cold = max(cold_size(im.words) for im in images)
    words = sum(len(im.words) for im in images)
    boot = words+len(images)
    frames = [size for plan in plans for _, _, size in plan.frames]
    return dict(devices=len(images), words=words, boot_commands=boot,
                boot_service=FRAME*boot, service=FRAME*boot+sum(frames),
                commands=boot+len(frames), wall=cold+length//slow,
                wall_fast=cold*slow+length, release=release,
                fast_ports=sum(k < slow for k in periods), slow_ports=periods.count(slow),
                tx_bits=tx, rx_bits=rx, nets=nets,
                edges=sum(cold+length//k for k in periods))


def split(specs, length, result, periods=None):
    """Keep the cold upload at the head of each continuous trace."""
    cursor = 0
    records = []
    offsets = []
    require(specs and len({s.get("joined", False) for s in specs}) == 1, "Inconsistent boot mode")
    joined = specs[0].get("joined", False)
    common = max(cold_size(s["words"]) for s in specs) if joined else None
    for spec in specs:
        upload = common if joined else cold_size(spec["words"])
        size = FIELDS*upload
        records.append(bytearray(result[cursor:cursor+size]))
        offsets.append(upload)
        cursor += size
    if periods is not None:
        require(len(result) == cursor+FIELDS*sum(length//p for p in periods), "Lean trace size")
        for t in range(1, length+1):
            for j, p in enumerate(periods):
                if t % p == 0:
                    records[j].extend(result[cursor:cursor+FIELDS])
                    cursor += FIELDS
        require(cursor == len(result), "Stray clock records")
        return records, offsets
    width = FIELDS*len(specs)
    require(len(result) == cursor+width*length, "Lean trace size")
    for j, rec in enumerate(records):
        for k in range(cursor+j*FIELDS, len(result), width):
            rec.extend(result[k:k+FIELDS])
    return records, offsets


@dataclass
class Trace:
    records: bytearray
    start: int

    def column(self, i, before=False):
        j = (self.start-int(before))*FIELDS+i
        return self.records[j::FIELDS][:self.length]

    @property
    def length(self):
        return len(self.records)//FIELDS-self.start

    def responses(self, plan, refused=()):
        def snapshot(t):
            i = (t+self.start)*FIELDS
            return {"miso": self.records[i+12], "ready": self.records[i+13]}
        rows = []
        for j, (k, req, n) in enumerate(plan.frames):
            try:
                rsp = receive(req, [snapshot(t) for t in range(k, k+n)])
            except StreamRejected as exc:
                rsp = exc.receipt
                if j not in refused or rsp.code != Code.REJECTED:
                    raise
            rows.append(rsp)
        require({i for i, q in enumerate(rows) if q.code == Code.REJECTED} == set(refused),
                "Expected rejection missing")
        return rows

    def quiet(self, until):
        """Check all host inputs after simultaneous START and before readout."""
        require(FRAME < until <= self.length, "Empty or invalid host idle interval")
        for k, v in ((5, 1), (6, 0), (7, 0)):
            require(self.column(k)[FRAME:until] == bytes([v])*(until-FRAME), "Host activity")

    def stops(self):
        busy = self.column(14)
        return [t for t in range(1, len(busy)) if busy[t-1] and not busy[t]]


def connected(traces, wires, periods=None):
    """Allow propagation delays, inspect pre-edge drives, deny strong highs."""
    require(len(traces) == len(wires) > 0, "Network shape")
    periods = (1,)*len(traces) if periods is None else periods
    require(len(periods) == len(traces), "Clock count")
    n = traces[0].length * periods[0]
    drives = [tr.column(16, before=True) for tr in traces]
    for i, trace in enumerate(traces):
        require(len(drives[i]) == trace.length and trace.length*periods[i] == n, "Clock mismatch")
        require(not any(a & b for a, b in zip(trace.column(15), trace.column(16), strict=True)),
                "Strong high driver")

    def level(line, t):
        for d in line:
            # At time t a port of period p has taken floor(t/p) edges.
            if t >= d.delay and (drives[d.chip][(t-d.delay)//periods[d.chip]] >> d.pin) & 1:
                return 0
        return 1

    lines = {}

    def samples(line, p):
        key = tuple(line), p
        if key not in lines:
            require(all(d.chip < len(traces) for d in line), "Unknown chip")
            lines[key] = bytes(level(line, t) for t in range(p-1, n, p))
        return lines[key]

    for i, (tr, (x, y)) in enumerate(zip(traces, wires, strict=True)):
        p = periods[i]
        actual = tr.column(19)
        expected = bytes(a | (b << 1) for a, b in zip(samples(x, p), samples(y, p), strict=True))
        if actual != expected:
            t = next(j for j in range(len(actual)) if expected[j] != actual[j])
            raise RuntimeError(f"Chip {i} clock {t}: resolved {expected[t]}, supplied {actual[t]}")


def boot_joined(chip, image, gap=0):
    """Apply the same cold installation while every connected input is high."""
    class Joined:
        def tick(self, *, drive, **other):
            return chip.tick(drive=PadDrive(levels=3, enabled=3), **other)
    return boot(Joined(), image, gap=gap)


def replay(runner, name, images, scripts, traces, *, joined=False):
    """Re-execute using the assumed pre-edge inputs, up to four chips at a time."""
    parts = []
    measured = []
    for k in range(0, len(traces), 4):
        n = min(4, len(traces)-k)
        with runner(f"{name}-{k}", n, scripted=True) as (chips, _, report):
            paths = [Path(c.record_sink.stream.name) for c in chips]

            def feed(entry):
                # One precomputed script, one simulator pipe and one sink.
                # The combined wire history is checked again after all parts.
                i, chip = entry
                trace = traces[i]
                if joined:
                    gap = trace.start - cold_size(images[i].words)
                    first_seq = boot_joined(chip, images[i], gap)
                else:
                    first_seq = boot(chip, images[i])
                require(chip.cycle == trace.start and first_seq == len(images[i].words)+1, "Upload")
                host = encode(scripts[i], trace.length).encode("ascii")
                for t, raw in enumerate(trace.column(19)):
                    value = host[t]-48
                    chip.tick(csn=value >> 5, sck=(value >> 4) & 1, mosi=value & 15,
                              drive=PadDrive(levels=raw, enabled=3))

            with ThreadPoolExecutor(max_workers=n) as workers:
                list(workers.map(feed, enumerate(chips, k)))
        parts.append(report)
        for i, path in enumerate(paths, k):
            actual = path.read_bytes()
            compare(traces[i].records, actual, f"{name} chip {i}")
            measured.append(Trace(actual, traces[i].start))
    return parts, measured


def execute(runner, name, images, wires, scripts, length, *, refused=(), joined=False,
            periods=None):
    """Period p advances at ticks p-1, 2p-1, ... of the common timeline."""
    clocks = (1,)*len(images) if periods is None else periods
    require(all(type(p) is int and p > 0 and length % p == 0 for p in clocks),
            "Every clock must have an edge at the end")
    specs = [specification(im, pair, plan, length//p)
             for im, pair, plan, p in zip(images, wires, scripts, clocks, strict=True)]
    if periods is not None:
        for spec, p in zip(specs, clocks, strict=True):
            spec["period"] = p
    if joined:
        for spec in specs:
            spec["joined"] = True
    before = sha256(SCRIPT.read_bytes()).hexdigest()
    inputs, result = reference(specs)
    require(before == sha256(SCRIPT.read_bytes()).hexdigest(), "Changed source driver")
    records, offsets = split(specs, length, result, periods)
    traces = list(map(Trace, records, offsets))
    if joined:
        # Through the last COMMIT, require all sampled inputs high
        # and every driver released, including the cold reset record.
        for tr in traces:
            end = tr.start*FIELDS
            require(not any(tr.records[16:end:FIELDS]) and
                    tr.records[19:end:FIELDS] == bytes([3])*tr.start, "Cold wiring")
    connected(traces, wires, periods)
    parts = []
    if runner is not None:
        parts, traces = replay(runner, name, images, scripts, traces, joined=joined)
        connected(traces, wires, periods)
    require(all(0 <= i < len(traces) for i, _ in refused), "Unknown reject port")
    replies = [tr.responses(p, [k for i, k in refused if i == j])
               for j, (tr, p) in enumerate(zip(traces, scripts, strict=True))]
    library, sampler, decoder = build()
    report = dict(name=name, partitions=parts, source_only=runner is None, clocks=length,
                  programs=[im.words for im in images], boot=offsets,
                  stimulus_sha256=inputs, reference_sha256=sha256(result).hexdigest(),
                  script_sha256=before, bank_sha256=library, sampler_sha256=sampler,
                  decoder_sha256=decoder, edges=len(result)//FIELDS,
                  packets=[[f"{r.packet:052x}" for r in log] for log in replies])
    return traces, replies, report


def summary(reports):
    """Content identity independent of partitioning and local paths."""
    records = {}
    edges = 0
    for case in reports:
        k = case["name"]
        require(k not in records and case["edges"] > 0, "Repeated or empty experiment")
        records[k] = case["reference_sha256"]
        edges += case["edges"]
    require(records, "Empty network suite")
    content = "".join(f"{name} {records[name]}\n" for name in sorted(records))
    return dict(sessions=len(records), chip_edges=edges, trace_sha256=sha256(content.encode()).hexdigest())
