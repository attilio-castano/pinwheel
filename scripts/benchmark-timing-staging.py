"""Measure local guard-03 input preparation. No worker, CAD or evidence migration.

Use --build for the retained build tree and --tag for a fresh local attempt.
Each sample owns one temporary input directory. Only the report survives.
"""
import argparse
import ctypes
import gzip
import os
from pathlib import Path
import platform
import shutil
import struct
import sys
import tempfile
from time import perf_counter

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import submission_extract as rcx
import timing_closure as tc
import timing_graph as graph
import timing_interface as interface
import timing_measure as measure
import timing_replay as replay
import timing_transitions as transitions


def private_size(path):
    """Darwin getattrlist(2) bytes freed by unlink, excluding shared extents."""
    if sys.platform != "darwin":
        return None
    # ATTR_CMN_RETURNED_ATTRS and ATTR_CMNEXT_PRIVATESIZE in the extended set.
    attrs = struct.pack("=HH5I", 5, 0, 0x80000000, 0, 0, 0, 8)
    data = ctypes.create_string_buffer(32)
    if ctypes.CDLL(None).getattrlist(os.fsencode(path), attrs, data, len(data), 0x20):
        return None
    size, _, _, _, _, returned, private = struct.unpack("=6Iq", data.raw)
    return private if size == len(data) and returned == 8 and private >= 0 else None


def footprint(root):
    stats = [p.stat() for p in root.iterdir()]
    spefs = list(root.glob("*.spef"))
    private = [private_size(p) for p in spefs]
    return dict(logical=sum(s.st_size for s in stats), blocks_bytes=sum(s.st_blocks * 512 for s in stats),
                spef_logical=sum(p.stat().st_size for p in spefs),
                spef_private=None if None in private else sum(private))


def log_sample(results, checks):
    """Compress each raw log independently and require exact round trips in RAM."""
    sizes = {}
    for level in (1, 6):
        raw = encoded = 0
        start = perf_counter()
        for key, row in checks.items():
            name = key + ".log"
            file_record(results, name, row["log_sha256"])
            data = (results / name).read_bytes()
            packed = gzip.compress(data, compresslevel=level, mtime=0)
            require(gzip.decompress(packed) == data, "Lossy log round trip")
            raw += len(data)
            encoded += len(packed)
        sizes[str(level)] = dict(original=raw, compressed=encoded, seconds=perf_counter() - start)
    return sizes


def benchmark(build, out):
    archive = build / "lean-timing"
    ready = build / "readiness/20261226"
    trial = ready / "inputs/frozen-evidence/8x4-hold-cap-20261107/trial-02"
    work, review = archive / "guard-03", archive / "guard-review-03"
    timing, extraction = work / "timing", work / "extraction"
    receipts = archive / "replay-pins-guard-03"
    file_record(receipts, "report.json", replay.PINS)
    file_record(review, "report.json", read_json(receipts / "report.json")["inputs"][review.name])
    matrix, hashes = graph.inputs(timing, review)
    request, _ = measure.sta.authority(trial)
    info = read_json(timing / "inputs.json")
    file_record(extraction, "receipt.json", info["extraction_sha256"])
    receipt = read_json(extraction / "receipt.json")
    plan = read_json(timing / "inputs/plan.json")
    controls = {p: sha for p, sha in plan["inputs"].items() if p.endswith(".spef")}
    active = {task["env"]["_CURRENT_SPEF_BY_CORNER"] for task in plan["tasks"]}
    require(len(matrix) == 18 and len(controls) == 6 and len(active) == 3, "Unexpected guard matrix")
    sizes = {p: (timing / "inputs" / Path(p).name).stat().st_size for p in controls}
    require(sum(sizes.values()) < 384 * 2**20, "Unexpected SPEF size")
    netlist = (work / "route/implemented.v", receipt["route"]["hashes"]["implemented.v"])

    def primary(dest):
        rcx.stage_timing(dest, extraction, ready / "dependencies", request, receipt["models"], trial)
        return measure.stage_plan(dest / "inputs", {"implemented.v": netlist}, True)

    def restage(dest):
        interface.stage_inputs(dest, timing, plan)
        write(dest / "inputs/plan.json", plan)
        return digest(dest / "inputs/plan.json")

    def arcs(dest):
        return transitions.stage(dest, timing, hashes)[1]

    samples = []
    for _ in range(3):
        for stage in (primary, arcs, restage):
            require(shutil.disk_usage(out).free >= 2 * 2**30, "Insufficient scratch space")
            with tempfile.TemporaryDirectory(dir=out) as tmp:
                dest = Path(tmp)
                start = perf_counter()
                sha = stage(dest)
                middle = perf_counter()
                staged = measure.validate_inputs(dest, sha)
                stop = perf_counter()
                if stage != arcs:
                    require(sha == info["plan_sha256"], "Historical timing plan differs")
                require(all(staged["inputs"][p] == value for p, value in controls.items()), "Changed SPEFs")
                samples.append(dict(stage=stage.__name__, plan=sha, stage_s=middle - start,
                                    verify_s=stop - middle, **footprint(dest / "inputs")))
    require(len({s["plan"] for s in samples if s["stage"] == "arcs"}) == 1, "Unstable arc plan")
    checks = read_json(review / "checks.json")
    require(checks.keys() == matrix.keys(), "Wrong log inventory")
    return dict(host=platform.system(), release=platform.release(), python=platform.python_version(),
                matrix=tc.matrix_hash(matrix), review=digest(review / "report.json"), inputs=info,
                spef_unique=sum({sha: sizes[p] for p, sha in controls.items()}.values()),
                spef_outside_tasks=sum(sizes[p] for p in controls.keys() - active),
                samples=samples, gzip=log_sample(timing / "results", checks))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--tag", required=True)
    args = parser.parse_args()
    out = tc.fresh(args.tag)
    report = benchmark(args.build.resolve(strict=True), out)
    write(out / "report.json", report)
    print(out, digest(out / "report.json"))
