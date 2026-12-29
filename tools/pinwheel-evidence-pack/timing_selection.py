"""Finite dependencies of a reviewed 8×4 derivative. No native tool execution."""
from collections import Counter
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from streaming_8x4_tt_rehearsal import hash_string, read_json, relative_name, require
import timing_closure as tc
import timing_graph as graph
import timing_measure as tm

# These do not have independent hashes in the timing review. Capture them
# explicitly in the separately pinned selection, never by scanning build/.
EXTRA = {"route/" + name for name in ("before.rpt", "after.rpt", "container.log", "detours.json",
                                       "eco.guide", "placed.odb")} | {
    engine + "/" + name for engine in ("extraction", "timing") for name in ("execution.json", "container.log")}
SELECTION = "timing-selection.json"


def tag(value):
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", value), "Invalid timing directory tag")
    return value


def dependencies(load, selection_sha):
    """Rebuild the same path → original SHA map from source, archive or restore."""
    files = {}

    def bind(name, sha):
        relative_name(name)
        require(hash_string(sha) and files.setdefault(name, sha) == sha, f"Conflicting identity: {name}")

    def metadata(name, sha):
        bind(name, sha)
        return load(name, sha)

    selection = metadata(SELECTION, selection_sha)
    require(selection["schema"] == "pinwheel.timing-selection.v1"
            and isinstance(selection["additional_sha256"], dict) and selection["additional_sha256"].keys() == EXTRA,
            "Incomplete or unsupported timing selection")
    review = "lean-timing/" + tag(selection["review"])
    report = metadata(review + "/report.json", selection["review_sha256"])
    require(report["schema"] == "pinwheel.timing-derivative.v1" and report["qualified_timing"] is False
            and report["tapeout_ready"] is False, "Expected a diagnostic derivative review")
    work = "lean-timing/" + tag(report["attempt"])
    require(work != review, "Attempt and review need separate directories")
    for name, sha in selection["additional_sha256"].items():
        bind(work + "/" + name, sha)

    evidence = report["evidence"]
    require(isinstance(evidence, dict) and evidence.keys() == {"checks.json", "effects.json", "screen.json"},
            "Unexpected review evidence")
    checks = metadata(review + "/checks.json", evidence["checks.json"])
    screen = metadata(review + "/screen.json", evidence["screen.json"])
    require(screen["schema"] == "pinwheel.timing-screen.v1" and screen["qualified_timing"] is False
            and screen["matrix_sha256"] == report["matrix_sha256"], "Different or qualified timing screen")
    bind(review + "/effects.json", evidence["effects.json"])
    for name, key in (("matrix", "input"), ("options", "options"), ("windows", "output")):
        bind(f"{review}/{name}.tsv", screen[key + "_sha256"])

    route = report["route"]
    bind(work + "/request.json", route["request_sha256"])
    for name in ("design.def", "implemented.v", "design.odb", "edits.json", "native.json", "execution.json", "route.drc"):
        bind(work + "/route/" + name, route["hashes"][name])
    info = metadata(work + "/timing/inputs.json", selection["inputs_sha256"])
    receipt = metadata(work + "/extraction/receipt.json", info["extraction_sha256"])
    require(receipt["route"] == route and receipt["qualified_extraction"] is False, "Different extraction route")
    for engine, sha in (("extraction", receipt["plan_sha256"]), ("timing", info["plan_sha256"])):
        root = f"{work}/{engine}/inputs/"
        plan = metadata(root + "plan.json", sha)
        tm.check_plan(plan, engine == "timing")
        for path, expected in plan["inputs"].items():
            if Path(path).parent == Path("/work"):
                bind(root + Path(path).name, expected)
            else:
                require(path.startswith("/nix/store/"), "Unknown external worker dependency")
    for rc in tc.RC:
        model = receipt["models"][rc]
        bind(f"{work}/extraction/results/{rc}.log", model["log_sha256"])
        bind(f"{work}/extraction/results/{rc}.spef", model["extracted_sha256"])
        bind(f"{work}/timing/inputs/{rc}.spef", model["extracted_sha256"])
        bind(f"{work}/timing/inputs/archive-{rc}.spef", model["reference_sha256"])
    require(checks.keys() == {s + "-" + c for s in tc.SCENARIOS for c in tc.CORNERS}, "Wrong timing cases")
    for case, row in checks.items():
        bind(f"{work}/timing/results/{case}.log", row["log_sha256"])
        if case.startswith("stock-"):
            bind(f"{work}/timing/results/{case}.sdf", row["sdf_sha256"])

    # Only the reference views and authority that measured() actually reads.
    entry = "submission/" + tag(selection["entry"]) + "/current"
    bind(entry + "/inputs/design.def", tm.rcx.DEF)
    lef = "sg13cmos5l_stdcell.lef"
    bind(entry + "/inputs/" + lef, tm.rcx.LEF["sg13cmos5l_stdcell/lef/" + lef])
    bind(entry + "/timing/inputs/implemented.v", tm.rcx.VIEWS[tm.rcx.TOP + ".v"])
    trial = "readiness/" + tag(selection["readiness"]) + "/inputs/frozen-evidence/8x4-hold-cap-20261107/trial-02"
    for name, sha in tm.sta.AUTHORITY.items():
        bind(trial + "/timing-coverage-01/" + name, sha)
    return files, (work, review, entry + "/timing", trial)


def replay(build, roots):
    """Reassess the measurement. Never run archived code or recreate evidence."""
    work, review, timing, trial = (build / name for name in roots)
    report = read_json(review / "report.json")
    matrix, checks, route = tm.measured(work, timing, trial)
    original, sdfs = graph.inputs(work / "timing", review)
    require(matrix == original and route == report["route"]
            and json.loads(json.dumps(checks)) == read_json(review / "checks.json"), "Changed measurement")
    scenarios = {s: tc.summarize({k: row for k, row in matrix.items() if k.startswith(s + "-")})
                 for s in tc.SCENARIOS}
    screen = read_json(review / "screen.json")
    request = read_json(work / "request.json")
    guard = request.get("reserve_fs", request["guard_fs"])
    options = tc.CATALOGUES[request.get("catalogue", "pilot")]
    require(scenarios == report["scenarios"] == screen["scenarios"]
            and screen["matrix_sha256"] == tc.matrix_hash(matrix)
            and guard == report["guard_fs"] == screen["guard_fs"]
            and screen["assumptions_fs"] == {key: list(value) for key, value in options.items()},
            "Different measured scenarios or screen")
    choices = tc.verify_choices((review / "windows.tsv").read_text(), matrix, options, guard)
    require(Counter(choices.values()) == screen["counts"], "Changed screen choices")
    return dict(attempt=work.name, matrix_sha256=tc.matrix_hash(matrix), scenarios=scenarios, sdfs=len(sdfs),
                qualified_timing=False, tapeout_ready=False)
