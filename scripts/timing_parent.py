"""Project the published shuttle control's pad-to-slot timing onto the 8×4.

Trace only the positive-unate selected data paths through the controller
and row mux. The slot was empty. Final wires, loading, pad conditions and
host phase remain unknown. These are engineering stress tests.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
from zipfile import ZipFile

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from submission_parent_power import ARCHIVES, PREFIX
from submission_selector import WRAPPER
import timing_budget as tb
import timing_closure as tc
import timing_interface as ti
import timing_measure as tm

SDFS = {
    "nom_fast_1p32V_m40C": "524ff4bf1ed3e93a5a728b44f71057408143ec91252747465ebb3b9f5f785ecb",
    "nom_slow_1p08V_125C": "a3bb7c41c1f9f039a283725906b504281d81946ea5589a0e9ca1634163650421",
    "nom_typ_1p20V_25C": "c3f798446bdd946d08f1c0f0bed91627aca22831749b290e561d8aeb8d8d16c5",
}
PADS = [49, 48, *range(40, 48)]
ORDER = ["clk", "rst_n", *(f"ui_in[{i}]" for i in range(8))]
MUX = "top_I.branch[1].check_mask.mux_I."
PAD = "sg13cmos5l_IOPadIn"
AND = "sg13cmos5l_and2_2"
BUF = "sg13cmos5l_buf_8"
# Canonical trace derived by intake. Permit downstream replays from the
# bound paths even without the entire shuttle archive in the route job.
PATHS = "a3c22a86f8e3c9325b9342bf4e4c993cfc8f38ece5d8c6e7bb6492ce41464ba3"


def path(j):
    """Input word bit j runs from its pad to the unused block 17 output."""
    ctrl = f"top_I.ctrl_I.genblk2[1].pad_ui_in_buf_I[{j}].genblk1."
    row = MUX + f"zbuf_bus_iw_I[{j}].genblk1."
    slot = MUX + f"block[17].zbuf_iw_I[{j}].genblk1.cell0_I"
    return [(f"gpio[{PADS[j]}].gpio_I.genblk1.pad_I", PAD, "pad", "p2c"),
            (ctrl + "cell0_I", AND, "A", "X"), (ctrl + "cell1_I", BUF, "A", "X"),
            (row + "cell0_I", AND, "A", "X"), (row + "cell1_I", BUF, "A", "X"),
            (slot, AND, "A", "X")]


def pair(row):
    triplet = r"\((\d+\.\d{3}):(\d+\.\d{3}):(\d+\.\d{3})\)"
    match = re.fullmatch(triplet + " " + triplet, row)
    require(match is not None, "Expected two three-place ns triples")
    data = [int(v.replace(".", "")) for v in match.groups()]
    require(data[:3] == sorted(data[:3]) and data[3:] == sorted(data[3:]), "Invalid SDF interval")
    return data


def trace(raw):
    text = raw.decode().replace("\\", "")
    require('(DESIGN "tt_ihp_wrapper")' in text and '(TIMESCALE 1ns)' in text and '(DIVIDER .)' in text,
            "Unexpected shuttle SDF")
    wires, cells = defaultdict(list), defaultdict(list)
    for src, dst, delays in re.findall(r"\(INTERCONNECT (\S+) (\S+) ([^\n]+)\)\n", text):
        wires[dst].append((src, delays))
    for kind, inst, part in re.findall(r'\(CELLTYPE "([^"]+)"\)\n  \(INSTANCE ([^\n]+)\)\n(.+?)\n \)\n', text, re.S):
        cells[inst].append((kind, part))
    drivers = {src for sinks in wires.values() for src, _ in sinks}
    values = {}
    for j, signal in enumerate(ORDER):
        prev = f"pad_raw[{PADS[j]}]"
        steps = []
        for name, kind, input_pin, output in path(j):
            (source, link), = wires[name + "." + input_pin]
            (master, body), = cells[name]
            require(source == prev and master == kind, "Wrong pad route, pin or gate")
            arc, = re.findall(r"\(IOPATH " + input_pin + " " + output + r" ([^\n]+)\)\n", body)
            steps.extend([pair(link), pair(arc)])
            prev = name + "." + output
        require(prev not in drivers, "Slot no longer empty")
        values[signal] = dict(pad=PADS[j], ps=[sum(x) for x in zip(*steps, strict=True)], steps_ps=steps)
    return values


def intake(assets, selector):
    file_record(assets, "GDS.zip", ARCHIVES["GDS"][1])
    file_record(selector, "tt_user_module.v", WRAPPER)
    wrapper = (selector / "tt_user_module.v").read_text()
    require("assign { uio_in, ui_in, rst_n, clk } = iw;" in wrapper
            and "block_1_17" in wrapper and "tt_um_pinwheel_streaming_ready_d2 tt_um_I" in wrapper,
            "Different selected mux or input mapping")
    projections = {}
    with ZipFile(assets / "GDS.zip") as archive:
        for pvt, sha in SDFS.items():
            loc = PREFIX.removesuffix("def/") + f"sdf/{pvt}/tt_ihp_wrapper__{pvt}.sdf"
            raw = archive.read(loc)
            require(hashlib.sha256(raw).hexdigest() == sha, "Different parent delay set")
            projections[pvt] = trace(raw)
    return projections


def arrival(clock, data, derate):
    """fs relative to a rising clock. Allow 0.5 ps per recorded term for rounding."""
    early, late = (100 - derate) * 10, (100 + derate) * 10
    start = [(data[i] - 6) * early - (clock[2] + 6) * late for i in (0, 3)]
    end = [(data[i] + 6) * late - (clock[0] - 6) * early for i in (2, 5)]
    return dict(earliest=start, latest=end)


def checked(paths):
    raw = json.dumps(paths, sort_keys=True, separators=(",", ":")).encode()
    require(hashlib.sha256(raw).hexdigest() == PATHS, "Changed archive paths")
    return paths


def window(parent, table, derate):
    """Intersect arrival constraints across all matching PVT and macro RC cases."""
    ports = {k: {p: arrival(v["clk"]["ps"], v[p]["ps"], derate) for p in ORDER[1:]}
             for k, v in parent.items()}
    low, high = {}, {}
    for line in table.read_text().splitlines():
        corner, src, dst, _, h, _, _, s, _, _ = line.split("\t")
        if src not in ORDER[1:]:
            continue
        bound = ports[corner.split("-", 1)[1]][src]
        hold, setup = tb.changes(tb.REPLAY["edge"], (src, dst))
        slack = (int(h) + hold) // tb.tg.FS + min(bound["earliest"])
        latest = 4_000_000 - max(bound["latest"])
        low[src] = min(low.get(src, slack), slack)
        high[src] = min(high.get(src, latest), latest)
        require(int(s) + setup >= 0, "Initial setup already fails")
    require(sorted(low) == sorted(ORDER[1:]), "Missing channel")
    # Round the shared offset up to a 50 ps step. Use 50 ps of input reserve.
    phase = max(0, (50000 - min(low.values()) + 49999) // 50000) * 50000
    require(phase <= min(high.values()), "No projected offset inside 4 ns maximum")
    return dict(ports=ports, slack_fs=low, latest_fs=high, phase_fs=phase)


# Spread only on the pad-to-mux arcs. All on-chip timings use stock derates.
# Keep the five-profile pilot replayable. New runs exercise both drivers
# directly at zero phase and at the proposed offset, with both polarities.
PILOT = ("aligned", "stress", "split", "offset", "driver")
PROFILES = (*PILOT, "mux", "muxstress", "muxoffset")
MUX_DRIVEN = {"driver", "mux", "muxstress", "muxoffset"}
COLLAPSED = {"aligned", "stress", "offset", "muxstress", "muxoffset"}
DELAYED = {"driver", "offset", "muxoffset"}


def reset_probe(original):
    """Request both the synchronous and combinational reset cones directly."""
    end = '    puts "PINWHEEL_ELECTRICAL_COMPLETE $corner"'
    require(original.count(end) == 1, "Different timing probe")
    block = r"""    foreach mode {min max} {
        set reset_paths [find_timing_paths -corner $corner -path_delay $mode -from [get_ports rst_n] \
            -unique_paths_to_endpoint -endpoint_path_count 1 -group_path_count 20000]
        foreach rp $reset_paths {
            if {[$rp is_unconstrained] || [get_full_name [get_property $rp startpoint]] ne "rst_n"} {
                error "Invalid reset path"
            }
            set name [get_full_name [get_property $rp endpoint]]
            puts "PINWHEEL_RESET_PATH\t$mode\t$name\t[get_property $rp slack]"
        }
    }
"""
    return original.replace(end, block + end)


def reset_paths(text, endpoints):
    values = {"min": {}, "max": {}}
    for line in text.splitlines():
        if not line.startswith("PINWHEEL_RESET_PATH"):
            continue
        _, mode, endpoint, slack = line.split("\t")
        require(mode in values and endpoint in endpoints and endpoint not in values[mode],
                "Missing or unexpected reset endpoint")
        values[mode][endpoint] = tc.fs(slack)
    require(values["min"].keys() == values["max"].keys(), "Different setup and hold reset pins")
    return values


def reset_classes(text, endpoints, total):
    values = reset_paths(text, endpoints)
    groups = {}
    for dest in ("register", "port"):
        pins = {pin for pin in values["min"] if pin.endswith("/D") == (dest == "register")}
        require(2 * len(pins) == tb.COUNTS["rst_n", dest], "Incomplete reset cone")
        hold, pin = min((values["min"][k], k) for k in pins)
        groups[dest] = pin, hold, min(values["max"][k] for k in pins)
    require(all(abs(min(r[i] for r in groups.values()) - total[i]) <= 5 for i in (1, 2)),
            "Reset classes disagree with the measured reset path")
    return groups


def constraints(base, values, profile, offset):
    require(profile in PROFILES and (offset == 0 or profile in DELAYED), "Unexpected signal phase")
    spec = "set_input_delay -min 0.0 -clock $clocks $all_inputs_wo_clk_rst"
    require(base.count(spec) == 1, "Missing edge profile")
    unused = " ".join(f"uio_in[{i}]" for i in range(8))
    lines = [f"set_input_delay -min 0.0 -clock $clocks [get_ports {{ena {unused}}}]"]
    for port in ORDER[1:]:
        earliest = values[port]["earliest"]
        for direction, start in zip(("rise", "fall"), earliest, strict=True):
            if profile in COLLAPSED:
                start = min(earliest)
            when = (start + offset) / 1_000_000
            lines.append(f"set_input_delay -{direction} -min {when:.6f} -clock $clocks [get_ports {{{port}}}]")
    updated = base.replace(spec, "\n".join(lines))
    if profile in MUX_DRIVEN:
        # As a separate sensitivity, drive both clock and data with an AND2.
        # The selected cell is positive-unate through A with B enabled.
        require(updated.count("set_driving_cell ") == 2, "Unexpected drivers")
        updated = updated.replace("set_driving_cell ", "set_driving_cell -from_pin A ")
        updated += "\nset_driving_cell -lib_cell sg13cmos5l_buf_2 -pin X [get_ports ena]\n"
    return updated


def derive(host, forecasts, profiles):
    original = read_json(host / "inputs/plan.json")
    base = (host / "inputs/edge.sdc").read_text()
    source = {task["name"][5:]: task for task in original["tasks"] if task["name"].startswith("edge-")}
    require(set(source) == set(tc.CORNERS), "Incomplete edge measurement")
    jobs, texts = [], {}
    for profile in profiles:
        window = forecasts["raw" if profile == "aligned" else "stress"]
        phase = window["phase_fs"] if profile in DELAYED else 0
        for corner, task in source.items():
            pvt = corner.split("-", 1)[1]
            sdc = profile + "-" + pvt + ".sdc"
            texts[sdc] = constraints(base, window["ports"][pvt], profile, phase)
            env = task["env"].copy()
            require(env["_SDC_IN"] == "/work/edge.sdc" and env["SYNTH_DRIVING_CELL"] == "sg13cmos5l_buf_4/X"
                    and "SYNTH_CLK_DRIVING_CELL" not in env, "Unexpected edge task")
            env["_SDC_IN"] = "/work/" + sdc
            if profile in MUX_DRIVEN:
                env["SYNTH_DRIVING_CELL"] = AND + "/X"
            jobs.append(dict(task, name=profile + "-" + corner, env=env))
    if profiles != PILOT:
        texts["reset.tcl"] = reset_probe((host / "inputs/alternate.tcl").read_text())
        for job in jobs:
            require(job["probe"] == "alternate.tcl", "Unexpected original probe")
            job["probe"] = "reset.tcl"
    return dict(original, tasks=jobs), texts


def launch_checks(out, matrix, checks, original, forecasts, profiles):
    results = {}
    for profile in profiles:
        window = forecasts["raw" if profile == "aligned" else "stress"]
        phase = window["phase_fs"] if profile in DELAYED else 0
        cases, inputs, residual, reset = {}, {}, [], {}
        for corner in tc.CORNERS:
            key = profile + "-" + corner
            reference = "edge-" + corner
            cases[key] = matrix[key]
            text = (out / "results" / (key + ".log")).read_text()
            inputs[key] = ti.ports(text)
            if profiles != PILOT:
                groups = reset_classes(text, cases[key], inputs[key]["rst_n"])
                reset[corner] = {dest: list(row) for dest, row in groups.items()}
            bounds = window["ports"][corner.split("-", 1)[1]]
            if profile in MUX_DRIVEN:
                if profile in DELAYED and "mux" in profiles:
                    ref = ("mux" if profile == "driver" else "muxstress") + "-" + corner
                    at_zero = ti.ports((out / "results" / (ref + ".log")).read_text())
                    for pin, (_, h, s) in inputs[key].items():
                        _, h0, s0 = at_zero[pin]
                        residual.append(max(abs(h - h0 - (phase if pin != "ena" else 0)), abs(s - s0)))
                continue
            for pin, (_, h, s) in inputs[key].items():
                _, hold, setup = original[reference][pin]
                shifts = [v + phase for v in bounds[pin]["earliest"]] if pin != "ena" else [0]
                lo = min(shifts)
                hi = max(shifts) if profile == "split" else lo
                residual.append(max(0, hold + lo - h, h - hold - hi, abs(s - setup)))
        result = tc.summarize(cases)
        if reset:
            result["reset_classes"] = reset
        result.update(ports_fs={pin: min(v[pin][1] for v in inputs.values()) for pin in original[reference]},
                      max_shift_error_fs=max(residual, default=None),
                      electrical=max(lim["violations"] for k in cases for lim in checks[k]["limits"].values()),
                      pulse_ns=min(checks[k]["pulse_ns"] for k in cases))
        results[profile] = result
        print(profile, result["hold_fs"], result["setup_fs"], result["ports_fs"], result["max_shift_error_fs"])
    return results


def experiment(work, review, host, budget, trial, assets, selector, out, deps):
    profiles = PROFILES
    if not deps and read_json(out / "report.json")["schema"] == "pinwheel.pad-projection.v1":
        profiles = PILOT
    _, _, original, _ = ti.evidence(host, work / "timing", review, trial)
    record = read_json(budget / "report.json")
    require(record["interface"] == digest(host / "report.json") and tb.summary(record)["passed"]
            and record["solver"] == digest(tb.SOLVER), "Use a checked passing edge budget")
    file_record(budget, "classes.tsv", record["table"])
    require(assets and selector or not deps and assets is None and selector is None,
            "Need the archive and selector for new measurements")
    parent = checked(intake(assets, selector) if assets else read_json(out / "prediction.json")["paths"])
    forecasts = {k: window(parent, budget / "classes.tsv", d) for k, d in (("raw", 0), ("stress", 5))}
    prediction = dict(interface=record["interface"], budget=digest(budget / "report.json"), sdf=SDFS,
                      archive=ARCHIVES["GDS"][1], wrapper=WRAPPER, paths=parent, forecasts=forecasts)
    plan, texts = derive(host, forecasts, profiles)
    if deps:
        write(out / "prediction.json", prediction)
        ti.stage_inputs(out, host, plan)
    require(read_json(out / "prediction.json") == prediction, "Different projection")
    for name, text in texts.items():
        path = out / "inputs" / name
        if deps:
            path.write_text(text)
        require(path.read_text() == text, "Changed pad timing constraints")
        plan["inputs"]["/work/" + name] = digest(path)
    if deps:
        write(out / "inputs/plan.json", plan)
        tm.execute(out, deps, digest(out / "inputs/plan.json"))
    sha = digest(out / "inputs/plan.json")
    require(tm.validate_files(out, sha) == plan, "Changed parent timing study")
    request, _ = tm.sta.authority(trial)
    edits = read_json(work / "route/edits.json")["edits"]
    matrix, checks = tm.observations(out, request, edits, profiles)
    results = launch_checks(out, matrix, checks, original, forecasts, profiles)
    schema = "pinwheel.pad-projection.v1" if profiles == PILOT else "pinwheel.pad-projection.v2"
    report = dict(schema=schema, attempt=work.name, plan=sha, matrix=tc.matrix_hash(matrix),
                  prediction=digest(out / "prediction.json"), results=results, qualified_timing=False,
                  logs={k: v["log_sha256"] for k, v in checks.items()})
    if deps:
        write(out / "report.json", report)
    require(read_json(out / "report.json") == report, "Different results")
    require(all(r["max_shift_error_fs"] <= 5 for k, r in results.items()
                if k not in MUX_DRIVEN or k in DELAYED and profiles != PILOT),
            "Measured launch shift escaped the fixed-driver envelope")
    return report, forecasts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("attempt", "review", "interface", "budget", "tag"):
        parser.add_argument("--" + key, required=True)
    for key in ("trial", "assets", "selector"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--deps", type=Path, help="Run offline OpenSTA. Omit to verify a saved experiment")
    args = parser.parse_args()
    experiment(tb.directory(args.attempt), tb.directory(args.review), tb.directory(args.interface),
               tb.directory(args.budget), args.trial.resolve(strict=True), args.assets.resolve(strict=True),
               args.selector.resolve(strict=True), tc.fresh(args.tag) if args.deps else tb.directory(args.tag),
               args.deps.resolve(strict=True) if args.deps else None)
