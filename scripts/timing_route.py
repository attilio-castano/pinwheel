"""Route an isolated timing repair on a copy of the frozen database."""
import argparse
import fcntl
from pathlib import Path
import subprocess
import uuid

from streaming_8x4_e982_native import IMAGE
from streaming_8x4_e982_fanout_trial import TYP
from streaming_8x4_signoff_execute import owned_native
from streaming_8x4_tt_rehearsal import digest, read_json, require
from streaming_tt_signoff import write
from submission_precheck import ROOT, release
import timing_closure as tc

WORKER = ROOT / "scripts/timing_route_worker.py"
PLACEMENT = ROOT / "scripts/timing_placement.py"


def select(matrix, cells, scope):
    targets = {pin: kind for pin, kind in cells.items() if kind != "keep"}
    require(targets and all(pin.endswith("/D") and kind in tc.OPTIONS for pin, kind in targets.items()),
            "Cannot implement every selected cell")
    if scope == "all":
        return targets
    worst = sorted(targets, key=lambda p: (-tc.margins(matrix, p, 0)[0], p))
    if scope == "pilot":
        # One demonstrably exercised shift, the other changing-select shift,
        # the three worst deficits and the worst self-feedback endpoint.
        feedback = tc.summarize(matrix)["worst_feedback"]["pin"]
        pins = {tc.CRC, tc.REQUEST, feedback, *worst[:3]}
        require(len(pins) == 6 and pins <= targets.keys(), "Unexpected pilot inventory")
    elif scope == "crc":
        pins = {tc.CRC}
    else:
        raise ValueError("Unknown scope")
    return {p: targets[p] for p in sorted(pins)}


def prepare(timing, out, guard, scope, share=0):
    matrix = tc.baseline(timing)
    cells, report = tc.screen(out, matrix, guard)
    choices = select(matrix, cells, scope)
    require(0 <= share <= 7 and (not share or scope == "all"), "Use --share only for full-chip experiments")
    write(out / "request.json",
          dict(schema="pinwheel.timing-route.v1", scope=scope, guard_fs=guard, choices=choices,
               share=share, placement_sha256=digest(PLACEMENT),
               odb_sha256=release.ODB, lib_sha256=TYP, worker_sha256=digest(WORKER),
               source_commit=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
               matrix_sha256=report["matrix_sha256"], screen_sha256=digest(out / "screen.json")))
    print(out, len(choices), "private D leaves")


def run(out, odb, timing, deps):
    request = read_json(out / "request.json")
    report = read_json(out / "screen.json")
    matrix = tc.baseline(timing)
    cells = tc.verify_choices((out / "windows.tsv").read_text(), matrix, tc.OPTIONS, request["guard_fs"])
    require(request["choices"] == select(matrix, cells, request["scope"]) and
            request["screen_sha256"] == digest(out / "screen.json") and
            request["matrix_sha256"] == report["matrix_sha256"] == tc.FROZEN_MATRIX and
            report["output_sha256"] == digest(out / "windows.tsv"), "Timing screen changed")
    liberty = timing / "inputs/sg13cmos5l_stdcell_typ_1p20V_25C.lib"
    require(digest(odb) == request["odb_sha256"] == release.ODB and
            digest(liberty) == request["lib_sha256"] == TYP and
            digest(WORKER) == request["worker_sha256"] and digest(PLACEMENT) == request["placement_sha256"]
            and 0 <= request["share"] <= 7 and (not request["share"] or request["scope"] == "all"),
            "Source inputs changed")
    launch(out, odb, liberty, deps)
    require(digest(odb) == release.ODB and digest(WORKER) == request["worker_sha256"]
            and digest(PLACEMENT) == request["placement_sha256"], "Inputs changed")


def launch(out, odb, liberty, deps, *, edits=None):
    work = out / "route"
    work.mkdir()
    owner = str(uuid.uuid4())
    command = ["docker", "run", "--rm", "--pull", "never", "--name", "pinwheel-hold-" + owner[:8],
               "--label", "org.pinwheel.streaming8_owner=" + owner, "--network", "none",
               "--cpus", "1", "--memory", "6g", "--memory-swap", "6g", "--pids-limit", "256",
               "--read-only", "--tmpfs", "/tmp:rw,size=512m", "--cap-drop", "ALL",
               "--security-opt", "no-new-privileges", "--env", "PYTHONDONTWRITEBYTECODE=1",
               "--env", "PYTHONPATH=/work/scripts"]
    for path, name in ((odb, "input.odb"), (liberty, "typ.lib"), (out / "request.json", "request.json"),
                       (ROOT / "scripts", "scripts"), (work, "export")):
        command.extend(["--mount", f"type=bind,source={path},target=/work/{name}" +
                        ("" if name == "export" else ",readonly")])
    if edits:
        command.extend(["--mount", f"type=bind,source={edits},target=/work/parent.json,readonly"])
    command.extend(["--workdir", "/work/export", "--entrypoint", "openroad", IMAGE,
                    "-exit", "-python", "/work/scripts/" + WORKER.name])
    with (deps / "heavy.lock").open("rb") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        require(not (deps / "cleanup-unconfirmed.json").exists(), "Review prior cleanup")
        result = owned_native(command, work, owner, 3600)
    require(result["status"] == "completed" and result["exit_code"] == 0
            and result["container_termination"]["status"] == "absent", "See route/container.log")
    native = read_json(work / "native.json")
    print(out, native["markers"], "route markers, antenna result", native["antenna"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["prepare", "run"])
    parser.add_argument("--timing", required=True, type=Path)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--guard-fs", type=int, default=5000)
    parser.add_argument("--scope", choices=("crc", "pilot", "all"), default="pilot")
    parser.add_argument("--share", type=int, default=0,
                        help="Allow up to this many additional RESET_B pins on each retained constant (0-7)")
    parser.add_argument("--odb", type=Path)
    parser.add_argument("--deps", type=Path)
    args = parser.parse_args()
    if args.mode == "prepare":
        prepare(args.timing.resolve(), tc.fresh(args.tag), args.guard_fs, args.scope, args.share)
    else:
        out = tc.BASE / args.tag
        require(out.resolve() == out and out.parent == tc.BASE and args.odb and args.deps, "Check inputs")
        run(out, args.odb.resolve(strict=True), args.timing.resolve(strict=True), args.deps.resolve(strict=True))


if __name__ == "__main__":
    main()
