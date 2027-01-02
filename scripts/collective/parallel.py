"""Drive one connected Icarus network using only Pinwheel public ports.

Each row of stimulus has one 12-bit control per chip. The host cannot see
the pins until the simulator exits. In particular stimulus contains no raw
samples, responses or branch decisions. An optional switch on output 0
replaces a single device's contribution with its scripted fault.
"""
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import struct
import time

from process_group import run_captured
from streaming_8x4_jane_street_behavior import BRIDGE, TOP, compile_model
from streaming_ready_compile import validate_image
from streaming_transport import Opcode, command
from streaming_wire_cases import require

from . import bank
from .clocked import receive, transaction

HOST_IDLE = 32
RESET = 64
EDGE = 128
SUBSTITUTE = 256
SINK = 512
RECORD = struct.Struct("<I16B")
require(RECORD.size == bank.FIELDS, "Pin record changed")


def bridge(wires):
    """Integer tap delay counts fast ticks, even for a slow source."""
    n = len(wires)
    require(n and all(len(pair) == 2 for pair in wires), "Missing sampled inputs")
    depth = max((t.delay for pair in wires for bus in pair for t in bus), default=0)
    links = []
    for i, pair in enumerate(wires):
        for bit, bus in enumerate(pair):
            terms = []
            for t in bus:
                require(isinstance(t, bank.Tap) and t.chip < n, "Missing output")
                offset = 3*t.chip + t.pin
                terms.append(f"drive[{offset}]" if not t.delay else
                             f"past[{offset + 3*n*(t.delay-1)}]")
            high = "~(" + " | ".join(terms) + ")" if terms else "1'b1"
            links.append(f"  assign raw[{2*i+bit}] = {high};")
    wiring = "\n".join(links)
    return f"""`timescale 1ns/1ps
`default_nettype none
module {BRIDGE};
  localparam N = {n};
  localparam DELAY = {max(depth, 1)};
  reg [12*N-1:0] control;
  reg go;
  wire [2*N-1:0] raw;
  wire [3*N-1:0] drive;
  reg [3*N*DELAY-1:0] past;
  reg [3*N-1:0] beforeDrive;
  wire [6*N-1:0] sampled;
  reg [6*N-1:0] beforePins;
  wire [16*N-1:0] observations;
  integer stimulus, results;

  genvar i;
  generate for (i=0; i<N; i=i+1) begin : participant
    wire [11:0] c = control[12*i+:12];
    wire [1:0] data = raw[2*i+:2];
    wire [7:0] levels, enables, status;
    wire [7:0] ui = {{c[3:1], data, c[0], c[4], c[5]}};
    {TOP} chip (
      .ui_in(ui), .uo_out(status), .uio_in(8'b0),
      .uio_out(levels), .uio_oe(enables),
      .ena(1'b1), .clk(go && c[7]), .rst_n(!c[6]));
    assign drive[3*i+:3] = {{enables[2:1], c[8] ? c[9] : enables[0]}};
    assign sampled[6*i+:6] = {{data, status[3:0]}};
    wire invalid = (|status[7:6]) | (|enables[7:3]) | (|levels[7:3]) | (|(levels & enables));
    assign observations[16*i+:16] =
      {{invalid, 1'b0, status[5:4], levels[2:0], enables[2:0], beforePins[6*i+:6]}};
  end endgenerate

{wiring}

  initial begin
    go = 0;
    past = 0;
    stimulus = $fopen("stimulus.hex","r");
    results = $fopen("pins.hex","w");
    if (!stimulus || !results) $fatal(1, "missing pin file");
    while ($fscanf(stimulus, "%h", control) == 1) begin
      if (control[6]) past = 0;  // each trial starts with a released network
      #5;
      beforeDrive = drive;
      beforePins = sampled;
      #1 go = 1;
      #5 $fdisplay(results, "%h", observations);
      #1 go = 0;
      #1 past = (past << (3*N)) | beforeDrive;
    end
    if (!$feof(stimulus)) $fatal(1, "invalid stimulus");
    $fclose(results);
    $fclose(stimulus);
  end
endmodule
`default_nettype wire
"""


@lru_cache(maxsize=1024)
def upload(words, idle):
    """Each WRITE and COMMIT uses a complete ordinary quad transaction."""
    start = 1
    frames = []
    pins = bytearray()
    for i, word in enumerate((*words, None)):
        req = (command(i, Opcode.WRITE, address=i, word=word) if word is not None else
               command(i, Opcode.COMMIT, count=i, idle_enabled=idle))
        seq = transaction(req)
        frames.append((start, req, len(seq)))
        start += len(seq)
        pins.extend(32*f["csn"]+16*f["sck"]+f["mosi"] for f in seq)
    return tuple(frames), bytes(pins)


def controls(job, i, cold):
    """Expand the port's cold upload and then its script at the local clock rate."""
    image, period = job.images[i], job.periods[i]
    validate_image(image)
    require(image.idle_levels == 0, "Only passive highs supported")
    require(type(period) is int and period > 0 and job.length % period == 0, "Clock divider")
    _, sequence = upload(image.words, image.idle_enabled)
    yield EDGE | RESET | HOST_IDLE
    for _ in range(cold-1-len(sequence)):
        yield EDGE | HOST_IDLE
    for v in sequence:
        yield EDGE | v
    for code in bank.encode(job.plans[i], job.length//period):
        for _ in range(period-1):
            yield HOST_IDLE
        yield EDGE | (ord(code)-48)


@dataclass(frozen=True)
class Run:
    job: object
    fault: int | None = None
    action: bytes = b""
    fault_from: int = 0  # number of honest ticks after the cold upload

    @property
    def cold(self):
        return max(bank.cold_size(image.words) for image in self.job.images)

    def stimulus(self):
        n = len(self.job.images)
        require(n == len(self.job.periods) == len(self.job.plans) == len(self.job.wires),
                "Need one image, period, host script and tap pair per chip")
        require(type(self.fault_from) is int and 0 <= self.fault_from < self.job.length,
                "Invalid start of fault")
        if self.fault is not None:
            require(type(self.fault) is int and self.fault in range(n) and
                    len(self.action) == self.job.length-self.fault_from and set(self.action) <= {0, 1},
                    "Expected binary fault action on every substituted tick")
        else:
            require(not self.action and not self.fault_from, "Unexpected fault actions")
        cold = self.cold
        ports = [controls(self.job, i, cold) for i in range(n)]
        for t, values in enumerate(zip(*ports, strict=True)):
            word = sum(v << (12*i) for i, v in enumerate(values))
            if self.fault is not None and t >= cold+self.fault_from:
                v = SUBSTITUTE | (SINK if self.action[t-cold-self.fault_from] else 0)
                word |= v << (12*self.fault)
            yield word

    def read(self, inputs, outputs):
        """Produce the same public 20-byte records as CollectiveBank.lean."""
        n, cold = len(self.job.images), self.cold
        traces = [bank.Trace(bytearray(), cold) for _ in range(n)]
        for expected in self.stimulus():
            c = take(inputs, 3*n)
            require(c == expected, "Changed stimulus")
            v = take(outputs, 4*n)
            for port in traces:
                require(not (v & 0xc000), "Reserved output or strong high drive")
                if c & EDGE:
                    pins = port.records
                    raw, levels, enables = (v >> 4) & 3, (v >> 9) & 7, (v >> 6) & 7
                    wires = raw | (252 ^ (enables << 2))
                    pins.extend(RECORD.pack(len(pins)//bank.FIELDS+1,
                                            bool(c & RESET), c >> 5 & 1, c >> 4 & 1, c & 15,
                                            raw, 3, 0, 255, v & 15, v >> 12 & 1, v >> 13 & 1,
                                            levels, enables, wires, 255, raw))
                c >>= 12
                v >>= 16
        for port, image, period in zip(traces, self.job.images, self.job.periods, strict=True):
            require(port.length*period == self.job.length, "Wrong port length")
            check_upload(port, image)
        if self.fault is None:
            bank.connected(traces, self.job.wires, self.job.periods)
        return traces


def take(stream, width):
    line = stream.readline().strip()
    require(len(line) == width and not set(line).difference(b"0123456789abcdefABCDEF"),
            f"Invalid or missing pin row in {stream.name}: {line[:96]!r}")
    return int(line, 16)


def sample(tr, start, count):
    """READY is post-edge, MISO pre-edge. Indices here include the cold upload."""
    rows = tr.records
    stop = (start+count)*bank.FIELDS
    require(0 <= start and stop <= len(rows), "Bad receipt interval")
    return [{"miso": rows[k+12], "ready": rows[k+13]} for k in range(start*bank.FIELDS, stop, bank.FIELDS)]


def check_upload(tr, image):
    end = tr.start*bank.FIELDS
    require(not any(tr.records[16:end:bank.FIELDS]) and tr.records[19:end:bank.FIELDS] == b"\3"*tr.start,
            "Active wire at boot")
    gap = tr.start-bank.cold_size(image.words)
    frames, _ = upload(image.words, image.idle_enabled)
    for t, req, count in frames:
        response = receive(req, sample(tr, gap+t, count))
    require(response.valid and response.generation == 1 and response.transfer == 0, "Wrong boot tag")


def identity(traces, periods):
    """Cold uploads in chip order, then interleaved active edges in time order."""
    seq = sha256()
    for tr in traces:
        seq.update(tr.records[:tr.start*bank.FIELDS])
    length = traces[0].length*periods[0]
    for t in range(1, length+1):
        for tr, p in zip(traces, periods, strict=True):
            if not t % p:
                k = (tr.start+t//p)*bank.FIELDS
                seq.update(tr.records[k-bank.FIELDS:k])
    return seq.hexdigest()


@dataclass(frozen=True)
class Machine:
    vvp: Path
    executable: Path
    wires: tuple

    def run(self, out, cases, *, deadline=None):
        """Batch independent cold trials with one topology per compilation."""
        out.mkdir()
        require(cases and all(c.job.wires == self.wires for c in cases), "Wiring changed")
        width = 3*len(self.wires)
        stimulus = out / "stimulus.hex"
        with stimulus.open("x") as f:
            for case in cases:
                for pins in case.stimulus():
                    f.write(f"{pins:0{width}x}\n")
        log = out / "simulate.log"
        seconds = 600 if deadline is None else min(600, deadline-time.monotonic())
        require(seconds > 0, "No time left for simulation")
        process = run_captured([str(self.vvp), str(self.executable)], cwd=out,
                               timeout=seconds, log_path=log)
        require(process.returncode == 0, f"Simulation failed, see {log}")
        with stimulus.open("rb") as feed, (out / "pins.hex").open("rb") as answers:
            traces = [c.read(feed, answers) for c in cases]
            require(not feed.read(1) and not answers.read(1), "Unexpected extra pin history")
            return traces


def compile_network(compiler, vvp, sources, out, wires):
    out.mkdir()
    tb = out / "network.sv"
    tb.write_text(bridge(wires))
    exe, log = compile_model(compiler, out, "network", [*sources, tb])
    require("will not be driven" not in (out / "network-compile.log").read_text(errors="replace"),
            "Simulator reports undriven signals")
    return Machine(vvp, exe.resolve(), wires), log
