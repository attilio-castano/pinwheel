"""Attempt a separate standard Tiny Tapeout 8×4 build without changing the entry."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

import streaming_8x4_tt_clean_harden as harden
import streaming_8x4_jane_street_behavior as behavior
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_ready_hx711 import demonstrate
from streaming_tt_signoff import write
from submission_package import INPUTS, hosted_identity, source_inputs
from submission_precheck import CURRENT, PDK, ROOT, TOP, release

STOCK = harden.Flow(
    template="3b87b05b738e62103995470f655c4d218d6407fb",
    support=CURRENT.support, action=CURRENT.action, pdk=CURRENT.pdk,
    version="3.1.0",
    image="ghcr.io/librelane/librelane@sha256:ba8fb4d80f3139dc02d0034c0f0f34b9cdcab6fc1db4bb0d6c87543b864b6a66",
    handoff="d8d79b2e88390b67396a8b2e41b5d7dfa0e38866f3016d39cbacc05ff3e89db0",
)
TEMPLATE_CONFIG = "7766d605c208be88c9ba61d41f406fd404b10168397f4160a637f2b9905574a5"
ACTION = "9bc0dfa68f5255114494f3ae84f6415156c5fed9edf088ecdde317e1ac02c6be"
MERGED = "7edd145f113bff8fe84a993ea55eb186037af9cd10cffa06109dcc9da3a09dc3"


def input_hashes():
    hashes = {name: INPUTS[name] for name in harden.BASELINE}
    require(hashlib.sha256(json.dumps(hashes, sort_keys=True).encode()).hexdigest() == STOCK.handoff,
            "Review changes to the standard flow inputs")
    return hashes


def hosted_inputs():
    """In the separate standard-flow job, keep a real Git checkout for TT provenance."""
    source_inputs()
    require(set((ROOT / "docs").iterdir()) == {ROOT / "docs/info.md"}
            and {p.name for p in (ROOT / "src").iterdir()} == set(release.RTL),
            "Run this step on the clean, sparse standard-flow checkout")
    template = ROOT / ".tt-template"
    file_record(template, "src/config.json", TEMPLATE_CONFIG)
    with (ROOT / "src/config.json").open("xb") as output:
        output.write((template / "src/config.json").read_bytes())
    file_record(ROOT, "src/config.json", TEMPLATE_CONFIG)


def identity(directory, repository, commit, run):
    expected = hosted_identity(repository, commit, run)
    info = read_json(directory / "commit_id.json")
    require(info["repo"] in (expected["repo"], expected["repo"] + ".git") and info["commit"] == commit
            and info["workflow_url"] == expected["workflow_url"] and info["app"].startswith("Tiny Tapeout ")
            and info["app"].endswith(" " + STOCK.support[:8]), "Stock build provenance changed")
    pdk = read_json(directory / "pdk.json")
    require(pdk == dict(FLOW_NAME="LibreLane", FLOW_VERSION=STOCK.version, PDK=PDK,
                        PDK_SOURCE="IHP-Open-PDK", PDK_VERSION=STOCK.pdk), "Review stock tool and PDK revisions")
    return info, pdk


def hosted_output():
    source_inputs()
    directory = ROOT / "tt_submission"
    info, pdk = identity(directory, os.environ["GITHUB_REPOSITORY"], os.environ["GITHUB_SHA"],
                         os.environ["GITHUB_RUN_ID"])
    file_record(ROOT, "src/config.json", TEMPLATE_CONFIG)
    file_record(ROOT, "src/config_merged.json", MERGED)
    files = [directory / (TOP + "." + ext) for ext in ("gds", "lef", "v", "oas")]
    require(all(p.is_file() and not p.is_symlink() and p.stat().st_size for p in files), "Missing stock views")
    print(json.dumps(dict(schema="pinwheel.stock-build.v1", identity=info, pdk=pdk, merged_config=MERGED,
                          views={p.name: digest(p) for p in files}, release_approved=False), sort_keys=True, indent=2))


def stage(out, deps, rtl):
    require(not out.exists(), "Preserve previous attempts")
    release.check_action(deps / "action", CURRENT)
    file_record(deps / "action", "action.yml", ACTION)
    source = read_json(rtl / "report.json")
    require(source["passed"] is True and source["rtl_identical"] is True and source["worktree_clean"] is True
            and re.fullmatch("[0-9a-f]{40}", source["source_commit"]), "Use a clean RTL regeneration")
    handoff = out / "source"
    files = {}
    for name, expected in input_hashes().items():
        original = rtl if name.startswith("src/") else ROOT
        files[name] = file_record(original, name, expected)
        (handoff / name).parent.mkdir(parents=True, exist_ok=True)
        (handoff / name).write_bytes((original / name).read_bytes())
    harden.stage_project(out, deps / "template", deps / "support", deps / "tt-venv/bin/python",
                         handoff, files, source["source_commit"], STOCK)
    file_record(out / "project", "src/config.json", TEMPLATE_CONFIG)
    file_record(out / "project", "src/config_merged.json", MERGED)
    merged = out / "project/src/config_merged.json"
    write(out / "provenance.json", dict(action_sha256=ACTION, config_sha256=digest(merged),
                                        rtl_report_sha256=digest(rtl / "report.json"),
                                        stage_sha256=digest(out / "stage.json"), image=STOCK.image))
    print("Standard TT inputs", digest(merged), flush=True)


def exercise_synthesis(out, deps, corpus):
    """Drive the newly synthesized gates with inputs observed on the frozen layout."""
    record = read_json(out / "execution.json")
    require(record["mode"] == "synthesis-only" and record["status"] == "pass"
            and record["image"] == STOCK.image and record["stage_sha256"] == digest(out / "stage.json")
            and record["inputs_unchanged"] and record["cleanup"]["status"] == "absent",
            "Missing stock synthesis receipt")
    suite = deps / "tools/oss-cad-suite/bin"
    models = deps / "pdk" / harden.PDK / "libs.ref/sg13cmos5l_stdcell/verilog"
    require(behavior.model_revision(models) == STOCK.pdk, "Wrong synthesis model revision")
    vvp = suite / "vvp"
    harden.exercise_candidate(out, "synthesis", models, suite / "iverilog", vvp)
    directory = out / "wire-synthesis"
    wire = read_json(directory / "receipt.json")
    model = directory / "stock.vvp"
    require(wire["passed"] and digest(model) == wire["compiles"]["stock"]["output"]["sha256"],
            "Newly synthesized model changed")
    result = dict(netlist_sha256=wire["target_netlist_sha256"], wire_sha256=digest(directory / "receipt.json"),
                  sensor=demonstrate(vvp, model), traces={}, edges=0, routed=False)
    for name, sha in behavior.HISTORICAL.items():
        if name == behavior.MUTANT_TRACE:
            continue
        file_record(corpus, name, sha)
        require(behavior.replay_rtl(vvp, model, corpus / name) == sha, "Stock synthesis changed the trace")
        result["traces"][name] = sha
        result["edges"] += (corpus / name).stat().st_size // behavior.EDGE.size
        write(directory / "progress.json", result)
    require(result["edges"] == 509678 and digest(model) == wire["compiles"]["stock"]["output"]["sha256"],
            "Incomplete synthesis replay")
    write(directory / "comparison.json", result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rtl", type=Path, required=True, help="fresh check-release-rtl.py output directory")
    parser.add_argument("--deps", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    limit = parser.add_mutually_exclusive_group()
    limit.add_argument("--stage-only", action="store_true")
    limit.add_argument("--synthesis-only", action="store_true", help="stop after stock Yosys synthesis")
    parser.add_argument("--corpus", type=Path, help="with --synthesis-only, replay a frozen behavior directory")
    parser.add_argument("--timeout", type=int, default=21600, help="local wall-time limit in seconds")
    args = parser.parse_args()
    out, deps = args.out.resolve(), args.deps.resolve(strict=True)
    require(args.timeout > 0, "Supply a positive local time limit")
    require(not args.corpus or args.synthesis_only, "Only compare a separate synthesis run")
    require(out.is_relative_to(ROOT / "build") and re.fullmatch("[A-Za-z0-9_-]+", out.name),
            "Use a fresh build directory with a plain name")
    # Only this process and its children need the Homebrew Cairo library.
    if Path("/opt/homebrew/lib/libcairo.2.dylib").is_file():
        os.environ.setdefault("DYLD_FALLBACK_LIBRARY_PATH", "/opt/homebrew/lib")
    stage(out, deps, args.rtl.resolve(strict=True))
    if not args.stage_only:
        harden.run(out, deps / "pdk", (deps / "heavy.lock").resolve(strict=True), args.timeout, 4, "6g", flow=STOCK,
                   synthesis_only=args.synthesis_only)
        if args.corpus:
            exercise_synthesis(out, deps, args.corpus.resolve(strict=True))
        elif not args.synthesis_only:
            write(out / "candidate.json", harden.review_candidate(out, flow=STOCK)[1])


if __name__ == "__main__":
    main()
