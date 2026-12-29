"""Exercise two short shift paths on the frozen netlist and check rise and fall separately.

This diagnostic observes the public four-upload replay with extra probes.
No input is forced. Functional activity and the draft OpenSTA measurements
remain independent. Neither models an actual hold failure in silicon.
"""
import argparse
from pathlib import Path
import re

import streaming_8x4_jane_street_behavior as behavior
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_mapped_flow import quoted
from streaming_tt_signoff import write
import submission_extract as extraction
from submission_precheck import CURRENT, PDK, ROOT, TOP
import submission_reply_hold as reply
import submission_timing as timing
from timing_staging import copy_input

TRACE = "a4cacb076ff79221228d60c5ccda0a867a902944a64121c33a3a1c036ecd151c"
# Launch Q, launch D, capture D, then the three controls in data-path order.
# Both selected paths are noninverting with control values 100.
PINS = {
    "request": ("_0242_.Q", "_0242_.D", "_0246_.D", "_1954_._546_.S", "_1955_._521_.A", "_1956_._521_.A"),
    "crc": ("_1435_.Q", "_1435_.D", "_1439_.D", "_2055_._609_.S", "_2056_._609_.S", "_2057_._417_.A"),
}
CORNERS = ("nom_fast_1p32V_m40C", "nom_typ_1p20V_25C", "nom_slow_1p08V_125C")
LIMITS = ("max_slew", "max_capacitance", "max_fanout")


def instrument(out):
    def pin(p):
        return "dut.\\" + reply.FRONT + p[:-2] + " ." + p[-1]

    bridge = behavior.bridge_source(behavior.DEPTH)
    wires = [f"  wire [5:0] {name} = {{" + ", ".join(map(pin, pins)) + "};" for name, pins in PINS.items()]
    scope = "  integer activity;\n" + "\n".join(wires) + "\n  initial begin\n    activity=$fopen(" + quoted(
        out / "activity.txt") + ', "w");\n    if (!activity) $fatal(1, "Missing probe file");'
    clk = "      clk=1;#10;clk=0;"
    require(bridge.count("  initial begin") == bridge.count(clk) == 1, "Review probe placement")
    observed = ('      $fwrite(activity,"%b %b ",request,crc);\n' + clk +
                '\n      $fdisplay(activity,"%b %b",request,crc);')
    return bridge.replace("  initial begin", scope).replace(clk, observed)


def count(rows, index):
    result = {s: dict(launches=0, still_selected=0, first_edge=None) for s in ("rise", "fall")}
    # Skip the initial reset edge. All later binary states are required.
    for n, row in enumerate(rows[1:], start=2):
        p, q = row[index], row[index + 2]
        require(set(p + q) <= {"0", "1"} and p[1] == q[0], "Unexpected launch state")
        if p[3:] == "100":
            require(p[0] == p[2], "Selected path was not transparent before the edge")
        if q[3:] == "100":
            require(q[0] == q[2], "Selected path was not transparent after the edge")
        if p[0] != p[1] and p[3:] == "100":
            obs = result["rise" if p[1] == "1" else "fall"]
            obs["launches"] += 1
            obs["still_selected"] += int(q[3:] == "100")
            if not obs["first_edge"]:
                obs["first_edge"] = n
    return result


def monitor(out, deps, corpus):
    return monitor_model(out, deps, corpus, deps / "views" / (TOP + ".v"), behavior.NETLIST)


def monitor_model(out, deps, corpus, net, net_sha):
    suite = deps / "tools/oss-cad-suite/bin"
    models = deps / "pdk" / PDK / "libs.ref/sg13cmos5l_stdcell/verilog"
    trace = corpus / "exact-succession.bin"
    file_record(corpus, trace.name, TRACE)
    file_record(net.parent, net.name, net_sha)
    require(behavior.model_revision(models) == CURRENT.pdk, "Wrong IHP revision")
    for name, sha in behavior.PDK_MODELS.items():
        file_record(models, name, sha)
    bridge = out / "observed.sv"
    bridge.write_text(instrument(out))
    files = [*(models / n for n in behavior.PDK_MODELS), net, bridge]
    executable, meta = behavior.compile_model(suite / "iverilog", out, "observed", files)
    require(behavior.replay_rtl(suite / "vvp", executable, trace) == TRACE, "Public trace differed")
    path = out / "activity.txt"
    return dict(samples=observations(path), activity=digest(path), monitor=digest(bridge), public_trace=TRACE,
                compilation=meta, netlist=net_sha, models=behavior.PDK_MODELS)


def observations(path):
    rows = [s.split() for s in path.read_text().splitlines()]
    require(len(rows) == 22323 and all(len(r) == 4 and all(len(x) == 6 for x in r) for r in rows),
            "Lost probe observation")
    samples = {name: count(rows, i) for i, name in enumerate(PINS)}
    require([(o["launches"], o["still_selected"]) for x in samples.values() for o in x.values()]
            == [(428, 0), (387, 0), (0, 0), (2, 2)], "Unexpected shift activity")
    return samples


def probe():
    source = extraction.current_probe()
    header = source[:source.index('    puts "PINWHEEL_ELECTRICAL_CORNER')]
    trailer = source[source.index('    puts "PINWHEEL_ELECTRICAL_COMPLETE'):]
    lines = ["""    foreach check {max_slew max_capacitance max_fanout} {
        puts "PINWHEEL_LIMIT $check"
        report_check_types -corner $corner -$check -digits 6 -no_line_splits
        puts "PINWHEEL_VIOLATORS $check"
        report_check_types -corner $corner -$check -violators -max_count 20000 -digits 6 -no_line_splits
    }"""]
    for name, pins in PINS.items():
        start, _, end = [reply.FRONT + p[:-2] + "/" + p[-1] for p in pins[:3]]
        for edge in ("rise", "fall"):
            lines += [f'    puts "PINWHEEL_SHIFT {name} {edge}"',
                      f"    report_checks -corner $corner -path_delay min -through [get_pins {{{start}}}] "
                      f"-{edge}_to [get_pins {{{end}}}] -format full_clock_expanded -digits 6 -no_line_splits"]
    return header + "\n".join(lines) + "\n" + trailer


def stage(out, previous):
    # Reuse the exact current extracted inputs, stock and original SDCs and runtime.
    reply.paths(previous)
    prior = read_json(previous / "readback.json")
    file_record(previous, "inputs/plan.json", prior["plan_sha256"])
    plan = read_json(previous / "inputs/plan.json")
    require(plan["sta_sha256"] == extraction.STA, "OpenSTA changed")
    root = out / "inputs"
    root.mkdir()
    (out / "results").mkdir()
    for path, sha in plan["inputs"].items():
        p = Path(path)
        if p.parent != Path("/work"):
            continue
        file_record(previous / "inputs", p.name, sha)
        copy_input(previous / "inputs" / p.name, root / p.name, sha)
    file_record(root, "implemented.v", behavior.NETLIST)
    require((root / "alternate.tcl").read_text() == extraction.current_probe(), "Review changed timing probe")
    file_record(root, "worker.py", digest(Path(__file__).with_name("submission_sta_native.py")))
    tasks = [dict(task, probe="shifts.tcl") for task in plan["tasks"] if not task["name"].startswith("archive-")]
    require({task["name"] for task in tasks} == {f"{s}-{m}-{c}" for s in ("frozen", "stock")
                                               for m in ("MIN", "TYP", "MAX") for c in CORNERS} and len(tasks) == 18,
            "Unexpected corner coverage")
    (root / "shifts.tcl").write_text(probe())
    plan["inputs"]["/work/shifts.tcl"] = digest(root / "shifts.tcl")
    write(root / "plan.json", dict(plan, tasks=tasks))
    return digest(root / "plan.json")


def read_limits(text):
    limits = {}
    for key in LIMITS:
        pattern = rf"^PINWHEEL_LIMIT {key}\n(.*?)^PINWHEEL_VIOLATORS {key}\n(.*?)(?=^PINWHEEL_)"
        matches = re.findall(pattern, text, re.M | re.S)
        require(len(matches) == 1, "Missing or repeated limit report")
        worst, violations = matches[0]
        count = violations.count("(VIOLATED)")
        require(count < 20000 and (count > 0) == ("(VIOLATED)" in worst), "Review limit coverage")
        entries = re.findall(r"^\s*(\S+)\s+([\d.]+)\s+([\d.]+)\s+(-?[\d.]+)\s+\((MET|VIOLATED)\)$", worst, re.M)
        require(len(entries) == worst.count("(MET)") + worst.count("(VIOLATED)") <= 1, "Malformed limit report")
        record = dict(reported=bool(entries), violations=count)
        if entries:
            pin, bound, observed, margin, verdict = entries[0]
            require(abs(float(bound) - float(observed) - float(margin)) < 2e-6
                    and (float(margin) == 0 or (float(margin) < 0) == (verdict == "VIOLATED")),
                    "Inconsistent limit slack")
            record.update(pin=pin, limit=float(bound), observed=float(observed), margin=float(margin))
        limits[key] = record
    return limits


def read_paths(text, corner):
    blocks = re.findall(r"^PINWHEEL_SHIFT (\w+) (\w+)\n(.*?)(?=^PINWHEEL_)", text, re.M | re.S)
    require(len(blocks) == 4 and re.findall(r"^PINWHEEL_ELECTRICAL_COMPLETE (\S+)$", text, re.M) == [corner]
            and "Error:" not in text,
            "Incomplete shift timing")
    results = {}
    for name, edge, block in blocks:
        require(edge in {"rise", "fall"} and edge not in results.setdefault(name, {}), "Unexpected polarity")
        pins = PINS[name]
        start, _, end = [reply.FRONT + p[:-2] for p in pins[:3]]
        require(f"Startpoint: {start} " in block and f"Endpoint: {end} " in block and "Path Type: min" in block,
                "Unexpected shift endpoints")
        direction = "^" if edge == "rise" else "v"
        nodes = re.findall(r" ([v^]) (engine\.frontend\.\S+) \(sg13cmos5l_\w+\)", block)
        expected = [start + "/Q", *[reply.FRONT + p[:-2] + ("/X" if p.endswith(".S") else "/Y")
                                    for p in pins[3:]], end + "/D"]
        require([(d, p) for d, p in nodes if not p.endswith("/CLK")] == [(direction, p) for p in expected],
                "Unexpected direction or intermediate cells")
        (slack, result), = re.findall(r"^\s+(-?\d+\.\d+) +slack \((MET|VIOLATED)\)", block, re.M)
        require(float(slack) == 0 or (float(slack) < 0) == (result == "VIOLATED"), "Inconsistent hold slack")
        results[name][edge] = float(slack)
    require(results.keys() == PINS.keys(), "Missing register family")
    return results


def readback(out, previous, plan):
    file_record(out, "inputs/plan.json", plan)
    staged = read_json(out / "inputs/plan.json")
    source = read_json(previous / "inputs/plan.json")
    require(staged["inputs"] == {**source["inputs"], "/work/shifts.tcl": digest(out / "inputs/shifts.tcl")}
            and (out / "inputs/shifts.tcl").read_text() == probe() and staged["sta_sha256"] == extraction.STA
            and staged["tasks"] == [dict(r, probe="shifts.tcl") for r in source["tasks"]
                                    if not r["name"].startswith("archive-")], "Shift assumptions changed")
    cases = {}
    for task in staged["tasks"]:
        name = task["name"]
        log = out / "results" / (name + ".log")
        text = log.read_text()
        rows = read_paths(text, task["env"]["_CURRENT_CORNER_NAME"])
        whole = timing.endpoints((previous / "results" / log.name).read_text(), "min")
        for key, pins in PINS.items():
            endpoint = reply.FRONT + pins[2][:-2] + "/D"
            require(abs(whole[endpoint] - min(rows[key].values())) < 1.1e-6,
                    "Direction sweep did not recover the endpoint minimum")
        limits = read_limits(text)
        require(all(r["reported"] for r in limits.values()), "Missing electrical limit")
        cases[name] = dict(slack_ns=rows, electrical=limits, log_sha256=digest(log))
    require(len(cases) == 18, "Incomplete shift sweep")
    return cases


def verify(out, previous, corpus):
    result = read_json(out / "readback.json")
    activity = read_json(out / "activity.json")
    require(result["schema"] == "pinwheel.shift-hold.v2" and result["activity"] == activity
            and result["timing_sha256"] == digest(previous / "readback.json")
            and all(result[k] is False for k in ("constraints_changed", "timed_simulation", "qualified_timing")),
            "Wrong hold evidence or claim")
    file_record(corpus, "exact-succession.bin", TRACE)
    file_record(out, "observed.sv", activity["monitor"])
    file_record(out, "activity.txt", activity["activity"])
    require(activity["netlist"] == behavior.NETLIST and activity["public_trace"] == TRACE
            and activity["models"] == behavior.PDK_MODELS and activity["compilation"]["exit_code"] == 0
            and observations(out / "activity.txt") == activity["samples"], "Changed monitor results")
    cases = readback(out, previous, result["plan_sha256"])
    require(cases == result["cases"], "Changed shift timing")
    stock = [v for k, v in cases.items() if k.startswith("stock-")]
    return dict(report_sha256=digest(out / "readback.json"), samples=activity["samples"],
                fall_ns={name: min(c["slack_ns"][name]["fall"] for c in stock) for name in PINS},
                max_violations={k: max(c["electrical"][k]["violations"] for c in cases.values()) for k in LIMITS})


def run(out, deps, corpus, previous):
    require(out.is_relative_to(ROOT / "build"), "Keep diagnostics under build/")
    out.mkdir(parents=True)
    activity = monitor(out, deps, corpus)
    write(out / "activity.json", activity)
    plan = stage(out, previous)
    timing.execute(out, (deps / "heavy.lock").resolve(strict=True), image=extraction.STOCK.image)
    cases = readback(out, previous, plan)
    write(out / "readback.json", dict(schema="pinwheel.shift-hold.v2", plan_sha256=plan, cases=cases,
          timing_sha256=digest(previous / "readback.json"),
          activity=activity, constraints_changed=False, timed_simulation=False, qualified_timing=False))
    print(activity["samples"], cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("out", "deps", "corpus", "timing"):
        parser.add_argument("--" + flag, type=Path, required=True)
    args = parser.parse_args()
    run(args.out.resolve(), args.deps.resolve(strict=True), args.corpus.resolve(strict=True),
        args.timing.resolve(strict=True))
