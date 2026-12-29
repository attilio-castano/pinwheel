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
from streaming_ready_hx711 import NEXT_CONVERSION, demonstrate, try_program
from streaming_tt_signoff import write
from submission_package import ROOT, prepare
from submission_precheck import FROZEN, add_design, view_hashes
from submission_waveform import waveform

TRACE = "a4cacb076ff79221228d60c5ccda0a867a902944a64121c33a3a1c036ecd151c"


def tool(name):
    if os.environ.get("PINWHEEL_TOOLS"):
        path = Path(os.environ["PINWHEEL_TOOLS"]) / "oss-cad-suite/bin" / name
    else:
        path = Path(shutil.which(name) or ROOT / "build/tools/oss-cad-suite/bin" / name)
    require(path.is_file() and os.access(path, os.X_OK), f"Install Icarus Verilog and put {name} on PATH")
    return path.resolve()


def check_gate_warnings(log):
    rows = log.read_text(errors="replace").splitlines()
    require(not any("delayed signal" in line and "will not be driven" in line for line in rows),
            "This simulator leaves IHP flip-flop inputs undriven. Use the tested OSS CAD Suite "
            "2026-09-13 release for gate tests (see docs/submission.md).")


def run(out, asset=None, models=None, sensor=False, *, netlist=None, design=FROZEN, experiment=None):
    require(not (sensor and experiment), "Choose the fixed demo or the editable experiment")
    require(not (asset and netlist) and bool(asset or netlist) == bool(models),
            "Choose one gate source and supply the two IHP models together")
    require(models or design == FROZEN, "A physical implementation requires its gate model")
    compiler, vvp = tool("iverilog"), tool("vvp")
    bridge = out / "bridge.sv"
    bridge.write_text(bridge_source(DEPTH))
    sources = {"rtl": [ROOT / "src" / name for name in RTL]}
    for name, sha in RTL.items():
        file_record(ROOT / "src", name, sha)
    if asset is not None:
        overlay = out / "verified-inputs"
        prepare(asset, overlay, design)
        netlist = overlay / f"release/{TOP}.v"
    if netlist is not None:
        netlist_sha = view_hashes(design)[TOP + ".v"]
        file_record(netlist.parent, netlist.name, netlist_sha)
        for name, sha in PDK_MODELS.items():
            file_record(models, name, sha)
        sources["gates"] = [*(models / name for name in PDK_MODELS), netlist]
    runs = {}
    for label, files in sources.items():
        executable, compilation = compile_model(compiler, out, label, [*files, bridge])
        if label == "gates":
            check_gate_warnings(out / "gates-compile.log")
        if experiment:
            rows = try_program(vvp, executable, *experiment)
            if label == "gates":
                file_record(netlist.parent, netlist.name, netlist_sha)
                require(rows == runs["rtl"], "Edited program differs between RTL and gates")
            runs[label] = rows
            continue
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
        if label == "gates":
            file_record(netlist.parent, netlist.name, netlist_sha)
        write(out / "report.json", dict(runs=runs, complete=len(runs) == len(sources), board_exercised=False,
                                        design=design if netlist else None,
                                        netlist_sha256=netlist_sha if netlist else None))
    if experiment:
        # Keep free-form experiments separate from the fixed release regression.
        write(out / "experiment.json", dict(runs=runs, board_exercised=False,
                                            netlist_sha256=netlist_sha if netlist else None))
    return runs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sensor", action="store_true", help="also read the HX711 peer and test its gain selection")
    mode.add_argument("--try-hx711", choices=NEXT_CONVERSION, help="compare a custom read with A128 on the same chip")
    parser.add_argument("--low-ticks", type=int, help="PD_SCK low time after each data bit with --try-hx711 (1–256, default 4)")
    gate = parser.add_mutually_exclusive_group()
    gate.add_argument("--asset", type=Path, help="also run the selected gate netlist from the release input ZIP")
    gate.add_argument("--netlist", type=Path, help="also run the checked netlist from the TT output artifact")
    parser.add_argument("--models", type=Path, help="directory containing the two IHP functional Verilog models")
    parser.add_argument("--out", type=Path, help="fresh directory below build/ for logs and traces")
    add_design(parser)
    args = parser.parse_args()
    if bool(args.asset or args.netlist) != bool(args.models):
        parser.error("Use --models and one of --asset or --netlist together for the optional gate replay")
    if args.low_ticks is not None and (not args.try_hx711 or not 1 <= args.low_ticks <= 256):
        parser.error("Use --low-ticks with --try-hx711 and a count from 1 to 256")
    experiment = (args.try_hx711, args.low_ticks or 4) if args.try_hx711 else None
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
    runs = run(out, args.asset, args.models.resolve(strict=True) if args.models else None,
               args.sensor, netlist=args.netlist.absolute() if args.netlist else None, design=args.design,
               experiment=experiment)
    if experiment:
        for name, row in runs["rtl"].items():
            print(name, row["next_conversion"], " ".join(f"{w:016x}" for w in row["words"]))
            print(f"  {row['pulses']} rises, {row['low_cycles'][0]} ticks low after each data bit,"
                  f" sample {row['sample']}, next label {row['following']['sample']:+d}")
        print("PASS  " + " and ".join(runs) + " matched the requested timing and next channel")
        return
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
        pair = runs["rtl"]["sensor"]["gain_pair"]
        print(f"PASS  Same second program read {pair['control']['following']['sample']} after B32"
              f" and {pair['corrected']['following']['sample']} after A128 (test values)")
        paused = runs["rtl"]["sensor"]["paused"]
        print(f"PASS  One START read {paused['sample']} while the host was idle for 50,000 core clocks")
        print("PASS  Absent sensor timed out without a pulse")
        print("Clock comparison", out / "gain.svg")


if __name__ == "__main__":
    main()
