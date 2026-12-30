"""Compile unchanged Pinwheel RTL and replay selected multi-device experiments."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from collective import experiments as exp
from collective import (carry, clocked, correspondence, cycle, dynamic, equality, feedback_pins,
                        lanes, line, logic, order, parity, resident, sni, solo, table)
from collective.wires import instances
from streaming_8x4_jane_street_behavior import DEPTH, PDK_MODELS, RTL, TOP, bridge_source, compile_model
from streaming_8x4_tt_rehearsal import digest, file_record, require
from submission_precheck import GUARD, ROOT, view_hashes

SUITES = {f.__name__: f for f in (exp.intersection, exp.bus_controls, exp.xor, exp.timed_controls,
                                   exp.tournament, exp.byte_cases, resident.resident,
                                   resident.agreement, resident.threshold_cases, resident.sampling,
                                   dynamic.dynamic, dynamic.dynamic_controls, dynamic.selection,
                                   dynamic.lookup, equality.raw_equality, equality.ordering,
                                   equality.equality_control, clocked.concurrent, clocked.cold,
                                   order.trichotomy, order.clamp_controls,
                                   logic.logic, logic.streaming_xor, table.changing_table, table.table_control,
                                   sni.sni, sni.sni_controls, sni.sni_phase,
                                   lanes.striped, lanes.stripe_controls, solo.single_limit,
                                   line.line, line.line_controls, line.line_max, line.drift,
                                   carry.adder, carry.adder_controls, carry.adder_long,
                                   carry.adder_limit, carry.adder_cold, parity.parity,
                                   parity.parity_controls, cycle.cycle, cycle.cycle_controls,
                                   feedback_pins.feedback, feedback_pins.feedback_controls)}
DEFAULTS = tuple(SUITES)
# About 20 million edges per model. Request this traversal explicitly.
SUITES["feedback_full"] = feedback_pins.feedback_full


def tool(name):
    tools = os.environ.get("PINWHEEL_TOOLS")
    path = (Path(tools) / "oss-cad-suite/bin" / name if tools else
            Path(shutil.which(name) or ROOT / "build/tools/oss-cad-suite/bin" / name))
    require(path.is_file() and os.access(path, os.X_OK), f"Put {name} on PATH or set PINWHEEL_TOOLS")
    return path.resolve()


def git(*args):
    return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=ROOT, text=True).strip()


def save(path, data):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(data, stream, indent=2, sort_keys=True)
        stream.write("\n")


def inputs(netlist, models):
    files = {"rtl": {ROOT / "src" / name: sha for name, sha in RTL.items()}}
    if netlist:
        files["gates"] = {models / name: sha for name, sha in PDK_MODELS.items()}
        files["gates"][netlist] = view_hashes(GUARD)[TOP + ".v"]
    for group in files.values():
        for path, sha in group.items():
            file_record(path.parent, path.name, sha)
    return files


def run(args, out):
    started = time.monotonic()
    compiler, vvp = tool("iverilog"), tool("vvp")
    sources = inputs(args.netlist, args.models)
    bridge = out / "bridge.sv"
    bridge.write_text(bridge_source(DEPTH))
    tools = {str(p): digest(p) for p in (compiler, vvp)}
    provenance = dict(head=git("rev-parse", "HEAD"), changes=git("status", "--short"),
                      bridge_sha256=digest(bridge), tools=tools, board_exercised=False,
                      gate_design=GUARD if args.netlist else None,
                      sources={str(p): sha for group in sources.values() for p, sha in group.items()},
                      suites=args.suite)
    proofs = [suite for suite in args.suite if suite in correspondence.TRACES]
    if proofs:
        provenance["source_script_sha256"] = digest(correspondence.SCRIPT)
    save(out / "inputs.json", provenance)
    references = {suite: correspondence.emit(out, suite) for suite in proofs}
    results = {}
    for name, files in sources.items():
        folder = out / name
        folder.mkdir()
        executable, compilation = compile_model(compiler, folder, name, [*files, bridge])
        log = (folder / f"{name}-compile.log").read_text(errors="replace")
        require("will not be driven" not in log, f"{name} simulator reports undriven signals")
        save(folder / "build.json", compilation)
        results[name] = {}

        def runner(label, n, *, scripted=False):
            return instances(vvp, executable, folder / label, n, scripted=scripted)

        for suite in args.suite:
            print(f"{name}: {suite}", flush=True)
            result = SUITES[suite](runner)
            if suite in references:
                verified = correspondence.verify(references[suite], folder, suite)
                result = dict(cases=result, correspondence=verified)
            save(folder / f"{suite}.json", result)
            results[name][suite] = result
            if name == "gates":
                require(result == results["rtl"][suite], f"{suite} gate and RTL receipts differ")
    require(inputs(args.netlist, args.models) == sources and digest(bridge) == provenance["bridge_sha256"],
            "Input changed during replay")
    for suite, reference in references.items():
        require(digest(correspondence.SCRIPT) == provenance["source_script_sha256"] and
                (out / f"{correspondence.stem(suite)}.bin").read_bytes() == reference,
                f"{suite} reference changed during replay")
    summary = {name: hashlib.sha256(json.dumps(res, sort_keys=True).encode()).hexdigest()
               for name, res in results.items()}
    save(out / "passed.json", dict(provenance=provenance, result_sha256=summary,
                                   elapsed_seconds=round(time.monotonic() - started, 3)))
    print("Passed", summary, out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True, help="fresh name under build/collective/")
    parser.add_argument("--suite", action="append", choices=SUITES,
                        help="repeat to select, defaults to all except feedback_full")
    parser.add_argument("--netlist", type=Path, help="also simulate the guard-03 logical Verilog")
    parser.add_argument("--models", type=Path, help="directory with both IHP functional models")
    args = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", args.tag):
        parser.error("Invalid attempt name")
    if bool(args.netlist) != bool(args.models):
        parser.error("Provide --netlist and --models together")
    if args.netlist:
        args.netlist, args.models = args.netlist.absolute(), args.models.absolute()
    args.suite = args.suite or list(DEFAULTS)
    if len(set(args.suite)) != len(args.suite):
        parser.error("Select each suite once")
    out = ROOT / "build/collective" / args.tag
    require(out.resolve() == out and not out.exists(), "Need a fresh path under build/collective")
    out.mkdir(parents=True)
    run(args, out)


if __name__ == "__main__":
    main()
