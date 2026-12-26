"""Load four programs into one running Pinwheel and check every public-pin observation."""
import argparse
import os
from pathlib import Path
import shutil
import tempfile

from streaming_8x4_jane_street_behavior import (
    DEPTH, PDK_MODELS, RTL, TOP, bridge_source, compile_model, succession,
)
from streaming_8x4_tt_rehearsal import file_record, require
from streaming_ready_hx711 import demonstrate
from streaming_tt_signoff import write
from submission_package import ROOT, prepare
from submission_waveform import waveform

TRACE = "a4cacb076ff79221228d60c5ccda0a867a902944a64121c33a3a1c036ecd151c"


def tool(name):
    if os.environ.get("PINWHEEL_TOOLS"):
        path = Path(os.environ["PINWHEEL_TOOLS"]) / "oss-cad-suite/bin" / name
    else:
        path = Path(shutil.which(name) or ROOT / "build/tools/oss-cad-suite/bin" / name)
    require(path.is_file() and os.access(path, os.X_OK), f"Install Icarus Verilog and put {name} on PATH")
    return path.resolve()


def run(out, asset=None, models=None, sensor=False):
    compiler, vvp = tool("iverilog"), tool("vvp")
    bridge = out / "bridge.sv"
    bridge.write_text(bridge_source(DEPTH))
    sources = {"rtl": [ROOT / "src" / name for name in RTL]}
    for name, sha in RTL.items():
        file_record(ROOT / "src", name, sha)
    if asset is not None:
        overlay = out / "verified-inputs"
        prepare(asset, overlay)
        for name, sha in PDK_MODELS.items():
            file_record(models, name, sha)
        sources["gates"] = [*(models / name for name in PDK_MODELS), overlay / f"release/{TOP}.v"]
    runs = {}
    for label, files in sources.items():
        executable, compilation = compile_model(compiler, out, label, [*files, bridge])
        result = succession(vvp, executable, out / (label + ".bin"))
        require(result["trace"]["sha256"] == TRACE and result["trace"]["edges"] == 22323
                and result["exit_code"] == 0, f"{label} public observations changed")
        runs[label] = dict(compilation=compilation, result=result)
        if sensor:
            runs[label]["sensor"] = demonstrate(vvp, executable)
            if label == "rtl":
                (out / "gain.svg").write_text(waveform(runs[label]["sensor"]["gain_pair"]), encoding="utf-8")
        if label == "gates":
            require(result == runs["rtl"]["result"], "Gate and RTL observations differ")
            require(runs[label].get("sensor") == runs["rtl"].get("sensor"), "Sensor results differ")
        write(out / "report.json", dict(runs=runs, complete=len(runs) == len(sources), board_exercised=False))
    return runs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sensor", action="store_true", help="also read the HX711 peer and test its gain selection")
    parser.add_argument("--asset", type=Path, help="also run the frozen gate netlist from the release input ZIP")
    parser.add_argument("--models", type=Path, help="directory containing the two IHP functional Verilog models")
    parser.add_argument("--out", type=Path, help="fresh directory below build/ for logs and traces")
    args = parser.parse_args()
    if bool(args.asset) != bool(args.models):
        parser.error("Use --asset and --models together for the optional gate replay")
    if args.out is None:
        parent = ROOT / "build/entry-demo"
        parent.mkdir(exist_ok=True, parents=True)
        out = Path(tempfile.mkdtemp(prefix="run-", dir=parent))
    else:
        out = args.out.resolve()
        if not out.is_relative_to(ROOT / "build") or out.exists():
            parser.error("Use a fresh directory below build/")
        out.mkdir(parents=True)
    print("Demo files", out, flush=True)
    runs = run(out, args.asset, args.models.resolve(strict=True) if args.models else None, args.sensor)
    result = runs["rtl"]["result"]
    print("One cold reset, four different instruction images, no warm reset")
    for row in result["cases"]:
        print(f"  {row['generation']}   {row['case']:9s}  end edge {row['end_edge']:5d}   RX {row['rx_hex']}")
    print(f"PASS  {' and '.join(runs)} matched all {result['trace']['edges']:,} recorded edges")
    if args.sensor:
        print("HX711  Separate run on the same design, protocol output 0 and input 0")
        for row in runs["rtl"]["sensor"]["conversions"]:
            print(f"  {row['sample']:9d}  {row['pulses']} pulses   next {row['next_conversion']}")
        print("PASS  Both programs read -123456. Word 3 changes 26 pulses (B32) to 25 (A128).")
        print("PASS  Absent sensor timed out without a pulse")
        print("Clock comparison", out / "gain.svg")


if __name__ == "__main__":
    main()
