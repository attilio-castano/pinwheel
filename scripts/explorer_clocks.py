"""Collect and check the two independent I²C experiments used by the website.

Pass the directory of a successful check-i2c-fetch-retiming.py run to export
a candidate. Ordinary site builds only need the retained JSON and Git history.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
STOP_EXPORTER = ROOT / "scripts/ExplorerStop.lean"
VARIANTS = ("baseline", "late", "low")
SOURCES = (
    "Pinwheel/I2C/Bus.lean", "Pinwheel/I2C/Spec.lean",
    "Pinwheel/I2C/Controller.lean", "Pinwheel/I2C/Latency.lean",
    "Pinwheel/Hardware/Reactive/I2CReadTarget.lean", "Pinwheel/I2C/RegisterReadFetch.lean",
    "scripts/check-i2c-fetch-retiming.py", "scripts/reactive_fetch_replay.py",
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def wire_bits(run):
    """Decode complete clock pulses, skipping rises used to prepare START or STOP."""
    scl, sda = run["scl"], run["sda"]
    require(len(scl) == len(sda) and set(scl) == set(sda) == {"0", "1"}, "Invalid digital lines")
    arrivals = []
    pending = None
    for edge in range(1, len(scl)):
        if scl[edge - 1] == "0" and scl[edge] == "1":
            pending = edge
        elif scl[edge] == "0" and pending is not None:
            arrivals.append(pending)
            pending = None
        elif scl[edge] == "1" and sda[edge] != sda[edge - 1]:
            pending = None
    return "".join(sda[i] for i in arrivals), arrivals


def validate(traces):
    """Check the claims the reader sees, including the intentionally late sample."""
    require(traces["stopExporterSHA256"] == hashlib.sha256(STOP_EXPORTER.read_bytes()).hexdigest(),
            "Re-record the STOP example after changing its exporter.")
    require(set(traces["sourceHashes"]) == set(SOURCES), "Incomplete clock recording source list")
    stop = traces["stop"]
    a, b = stop["original"], stop["revised"]
    edge = b["stop"]
    require(a["stop"] == edge and a["outcome"] == "busFault" and b["outcome"] == "success",
            "Unexpected STOP result")
    for field in ("scl", "sda", "seen"):
        require(len(b[field]) == edge + 4 and a[field] == b[field][:edge + 1]
                and set(b[field]) == {"0", "1"}, "STOP traces must agree through the first check")
    require(b["seen"] == "11" + b["sda"][:-2] and b["sda"][edge-1:] == "01111"
            and b["scl"][edge-1:] == "11111" and b["seen"][edge:] == "0011",
            "Expected a two-clock echo and two consecutive high observations")
    # Address 0x53 with write bit, then byte 0xa6. Each is followed by a low ACK.
    write = f"{0x53:07b}00{0xA6:08b}0"
    require(wire_bits(a)[0] == write and wire_bits(b)[0] == write, "Wrong write or missing ACK")

    require(traces["window"] == {"earliestSample": 4, "latestSample": 5, "lowLimit": 9},
            "The experiment needs the directed 4–5 clock window")
    reference = traces["reads"]["baseline"]
    for name, distance, low in zip(VARIANTS, (5, 6, 5), (8, 8, 9), strict=True):
        run = traces["reads"][name]
        rise, sample, end = run["rise"], run["sample"], run["nextRise"]
        bits, arrivals = wire_bits(run)
        # Register selection followed by the read address, ACK, payload and final NACK.
        require(bits == write + f"{0x53:07b}10{run['payload']:08b}1" and arrivals[8] == rise,
                f"Recorded read differs from the byte or address on the wires for {name}")
        require(rise == reference["rise"] and sample - rise == distance and end - sample == low,
                f"Unexpected ACK timing for {name}")
        require(run["payload"] == 0x96 and run["sda"][sample - 1] == "0"
                and run["scl"][rise-1:end+1] == "0" + "1"*distance + "0"*low + "1",
                f"Wrong byte, ACK or wire timing for {name}")
        for wire in ("scl", "sda"):
            held, expected = run["held"], reference[wire]
            if name != "baseline":
                require((rise < held <= sample if name == "late" else sample < held < end),
                        f"Delay on the wrong side of the sample for {name}")
                expected = expected[:held] + expected[held-1] + expected[held:]
            require(len(expected) == 503 + (name != "baseline") and run[wire] == expected
                    and set(expected) == {"0", "1"}, f"Unexpected {wire} waveform for {name}")


def collect(directory):
    report = json.loads((directory / "report.json").read_text())
    require(report["passed"] is True, "Fetch replay did not pass")
    # A retained replay may predate unrelated library changes. Check its
    # original Git sources, and require the local STOP model to match it.
    for path, digest in report["source_sha256"].items():
        if (ROOT / path).is_file() and hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == digest:
            continue
        require(path not in SOURCES, f"Clock source differs from checkout: {path}")
        source = subprocess.check_output(
            ["git", "--no-replace-objects", "cat-file", "blob", f'{report["source_commit"]}:{path}'], cwd=ROOT)
        require(hashlib.sha256(source).hexdigest() == digest, f"Replay source differs from Git: {path}")
    stop = subprocess.check_output(["lake", "env", "lean", "-DwarningAsError=true", "--run", STOP_EXPORTER],
                                   cwd=ROOT, text=True)
    traces = dict(sourceRevision=report["source_commit"],
                  sourceHashes={path: report["source_sha256"][path] for path in SOURCES},
                  stopExporterSHA256=hashlib.sha256(STOP_EXPORTER.read_bytes()).hexdigest(),
                  stop=json.loads(stop), reads={})
    for name in VARIANTS:
        scenario = f"read-{name}"
        case = report["replay"]["cases"][scenario]
        path = f"replay/{scenario}.jsonl"
        raw = (directory / path).read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        require(digest == case["trace_sha256"] == report["artifact_sha256"][path],
                f"Wire trace does not match replay: {path}")
        rows = [json.loads(line) for line in raw.splitlines()]
        first = rows[0]["cycle"]
        require(len(rows) == case["edges"] and all(
            row["cycle"] == first + i and row["pads"]["known"] & 3 == 3 for i, row in enumerate(rows)),
            f"Incomplete observations in {path}")
        ack = case["ack_aperture"]
        require(traces.setdefault("window", ack["window"]) == ack["window"], "Different ACK windows")
        timing = {key: ack["timing"][key] - first for key in ("rise", "sample", "nextRise")}
        def levels(bit):
            return "".join(str((row["pads"]["wires"] >> bit) & 1) for row in rows)
        traces["reads"][name] = dict(**timing, scl=levels(0), sda=levels(1), traceSHA256=digest,
            held=None if case["held_edge"] is None else case["held_edge"] - first,
            payload=case["wire"]["payload_bytes"][0])
    validate(traces)
    return traces


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("replay", type=Path)
    args = parser.parse_args()
    result = collect(args.replay)
    output = ROOT / "build/explorer/clock-traces.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n")
    print(f"Wrote {output}")
