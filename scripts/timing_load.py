"""Project archived Tiny Tapeout return loads onto the selected Pinwheel slot.

Use the routed row mux itself, observed links from all 51 placed modules
and the pinned receiver pin capacitance ranges. No actual routed link to
Pinwheel is available. These two lumped load tests are sensitivity cases.
"""
import argparse
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
import hashlib
from pathlib import Path
import re
from zipfile import ZipFile

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_graph as tg
import timing_interface as ti
import timing_measure as tm
import timing_output as to
import timing_parent as tp
import timing_resistance as itf
import timing_select as sel
from timing_staging import copy_input

SPEFS = {
    "GDS": (tp.PREFIX.removesuffix("def/") + "spef/nom/tt_ihp_wrapper.nom.spef",
            "2659074f331e4c4bdef00de76ad54f1b293202ab7c8fda43050230c3e6c43248"),
    "macros": ("ol2/tt_top/spef/tt_mux.nom.spef",
               "3afc66efba18eeed15404813938ef3dafcadfa8b21d13b3354d4c9ccdb83b01d"),
}
PORTS = [f"{name}[{i}]" for name in ("uo_out", "uio_out", "uio_oe") for i in range(8)]
RECEIVERS = (("mux4_1", "A1"), ("antennanp", "A"))


def networks(text):
    require("*C_UNIT 1 PF\n" in text and "*R_UNIT 1 OHM\n" in text and '"PIN_CAP NONE"' in text,
            "Different SPEF units or pin convention")
    names = {i: n.replace("\\", "") for i, n in re.findall(r"^\*(\d+) (\S+)$", text, re.M)}
    for index, cap, body in re.findall(r"\*D_NET \*(\d+) (\S+)\n(.*?)\*END", text, re.S):
        yield names[index], Decimal(cap), body


def links(text):
    """Check the packing of every occupied return against its named terminals."""
    values = {}
    for n, cap, body in networks(text):
        match = re.fullmatch(r"top_I\.branch\[(\d+)\]\.check_mask\.block\[(\d+)\]\.um_I\.ow\[(\d+)\]", n)
        if not match:
            continue
        branch, block, i = map(int, match.groups())
        sink, = re.findall(r"^\*I \S+:um_ow\[(\d+)\] I \*D tt_mux$", body, re.M)
        source, = re.findall(r"^\*I \S+:(\S+) O \*D tt_um_\S+$", body, re.M)
        key = branch, block, i
        require(key not in values and i < 24 and int(sink) == 24 * block + i and source == PORTS[i]
                and cap > 0 and body.split("*RES\n")[1].split()[3:] == ["2.0497"], "Different return wiring")
        values[key] = cap
    slots = {(b, k) for b, k, _ in values}
    require(len(slots) == 51 and (1, 17) not in slots and len(values) == 51 * 24,
            "Incomplete parent or occupied slot")
    return min(values.values()), max(values.values())


def wire(total, body):
    """Price coupling once for reconciliation and zero or twice for sensitivity."""
    conn, cap = body.split("*CAP\n")
    loads = re.findall(r"^\*I \S+:(\S+) I \*D sg13cmos5l_(\w+)$", conn, re.M)
    require(sorted((cell, pin) for pin, cell in loads) == sorted(RECEIVERS)
            and conn.count("*I ") == 2, "Changed receiving pins")
    parts = [Decimal(0), Decimal(0)]
    for line in cap.split("*RES\n")[0].splitlines():
        row = line.split()
        require(len(row) in (3, 4) and Decimal(row[-1]) >= 0, "Invalid capacitance")
        parts[len(row) - 3] += Decimal(row[-1])
    ground, coupled = parts
    require(ground > 0 and abs(ground + coupled - total) <= Decimal("1e-8"), "Unreconciled wire capacitance")
    return ground, ground + 2 * coupled


def receivers(lib):
    require(lib.count("capacitive_load_unit (1,pf);") == 1, "Unexpected Liberty units")
    spans = []
    for cell, pin in RECEIVERS:
        _, p = lib.split(f"cell (sg13cmos5l_{cell}) {{")
        _, body = p.split("\n  cell (", 1)[0].split(f"pin ({pin}) {{")
        pin_text = body.split("\n    }", 1)[0]
        pairs = re.findall(r"(?:rise|fall)_capacitance_range \(([\d.]+), ([\d.]+)\);", pin_text)
        require(len(pairs) == 2 and all(0 < Decimal(x) <= Decimal(y) for x, y in pairs),
                "Missing or reversed pin range")
        spans.append((min(Decimal(x) for x, _ in pairs), max(Decimal(y) for _, y in pairs)))
    return tuple(map(sum, zip(*spans, strict=True)))


def project(assets, host):
    spef = {}
    for key, (name, sha) in SPEFS.items():
        file_record(assets, key + ".zip", tp.ARCHIVES[key][1])
        with ZipFile(assets / (key + ".zip")) as archive:
            raw = archive.read(name)
            require(hashlib.sha256(raw).hexdigest() == sha, "Changed archived network")
            spef[key] = raw.decode()
    link = links(spef["GDS"])
    ports = {f"um_ow[{408 + i}]": p for i, p in enumerate(PORTS) if p in to.OUTPUTS}
    wires = {}
    for net, total, body in networks(spef["macros"]):
        if net in ports:
            p = ports[net]
            require(p not in wires and f"*P {net} I\n" in body, "Wrong mux terminal")
            wires[p] = wire(total, body)
    require(wires.keys() == to.OUTPUTS, "Incomplete output bank")
    plan = read_json(host / "inputs/plan.json")
    values = {}
    for pvt in tc.PVT:
        filename = "sg13cmos5l_stdcell_" + pvt.removeprefix("nom_") + ".lib"
        file_record(host / "inputs", filename, plan["inputs"]["/work/" + filename])
        pins = receivers((host / "inputs" / filename).read_text())
        # Round outward from pF to integer aF.
        values[pvt] = {p: [int(((link[i] + pins[i] + wires[p][i]) * 1_000_000).to_integral_value(rounding=mode))
                           for i, mode in enumerate((ROUND_FLOOR, ROUND_CEILING))] for p in sorted(wires)}
    return values


DRIVERS = ("pads", "muxpads")
MODELS = ("base", "itf")
LEVELS = ("light", "heavy")
PROFILES = tuple(f"{m}_{level}_{d}" for m in MODELS for level in LEVELS for d in DRIVERS)


def constraints(before, values, index):
    old = "set_load $cap_load [all_outputs]"
    require(before.count(old) == 1 and set(values) == to.OUTPUTS and index in (0, 1)
            and all(0 < x < y for x, y in values.values()), "Unexpected load or port set")
    # Leave the untimed constant outputs alone. OpenSTA uses pF.
    fixed = " ".join(p for p in PORTS if p not in values)
    new = [f"set_load $cap_load [get_ports {{{fixed}}}]"]
    new += [f"set_load {values[p][index] / 1_000_000:.6f} [get_ports {{{p}}}]" for p in sorted(values)]
    return before.replace(old, "\n".join(new))


def derate(plan, rate):
    """Keep the parent projection fixed. Only change the macro early and late derates."""
    require(type(rate) is int and rate in (5, 6), "Expected stock or the six-percent sensitivity test")
    jobs = []
    for task in plan["tasks"]:
        env = task["env"]
        require(env["TIME_DERATING_CONSTRAINT"] == "5", "Expected stock reference case")
        jobs.append(dict(task, env=dict(env, TIME_DERATING_CONSTRAINT=str(rate))))
    return dict(plan, tasks=jobs)


def derive(output, values):
    plan = read_json(output / "inputs/plan.json")
    tasks = {task["name"]: task for task in plan["tasks"]}
    require(len(tasks) == len(plan["tasks"]) == 27, "Expected all zero-output cases")
    probe = (output / "inputs/alternate.tcl").read_text()
    require(probe == tm.probe(), "Changed port probe")
    jobs, texts = [], {"select.tcl": sel.probe(probe)}
    for model in MODELS:
        for driver in DRIVERS:
            for i, level in enumerate(LEVELS):
                for corner in tc.CORNERS:
                    key = driver + "-" + corner
                    task = tasks[key]
                    env = task["env"].copy()
                    rc, pvt = corner.split("-", 1)
                    require(task["probe"] == "alternate.tcl" and env["CLOCK_PERIOD"] == "20.0"
                            and env["CLOCK_UNCERTAINTY_CONSTRAINT"] == "0.25" and env["IO_DELAY_CONSTRAINT"] == "20"
                            and env["OUTPUT_CAP_LOAD"] == "6.0" and env["_SDC_IN"] == "/work/" + key + ".sdc"
                            and env["_CURRENT_SPEF_BY_CORNER"] == "/work/" + rc + ".spef",
                            "Different reference corner")
                    spec = (output / "inputs" / (key + ".sdc")).read_text()
                    require(spec.count("set_output_delay -min 0.0 -clock $clocks [all_outputs]") == 1,
                            "Expected zero output minimum")
                    commands = [line for line in spec.splitlines() if line.startswith("set_timing_derate")]
                    require(commands == ["set_timing_derate -early [expr 1-[expr $::env(TIME_DERATING_CONSTRAINT) / 100.0]]",
                                         "set_timing_derate -late [expr 1+[expr $::env(TIME_DERATING_CONSTRAINT) / 100.0]]"],
                            "Changed propagation derating commands")
                    sdc = level + "-" + key + ".sdc"
                    texts[sdc] = constraints(spec, values[pvt], i)
                    env["_SDC_IN"] = "/work/" + sdc
                    if model == "itf":
                        env["_CURRENT_SPEF_BY_CORNER"] = f"/work/alt-{rc}.spef"
                    jobs.append(dict(task, name=f"{model}_{level}_{key}", env=env, probe="select.tcl"))
    return dict(plan, tasks=jobs), texts


def compare(matrix, driver):
    """MAX alone is an exact resistance control. D checks are upstream of the loads."""
    port, register = [], []
    for model in MODELS:
        for corner in tc.CORNERS:
            a, b = [matrix[f"{model}_{k}_{driver}-{corner}"] for k in LEVELS]
            if corner.startswith("MAX-"):
                require(all(matrix[f"base_{k}_{driver}-{corner}"] == matrix[f"itf_{k}_{driver}-{corner}"]
                            for k in LEVELS), "MAX wire control changed")
            require(a.keys() == b.keys() and {p for p in a if not p.endswith("/D")} == to.OUTPUTS,
                    "Changed output set")
            for p, (_, h, s) in a.items():
                delta = b[p][1] - h, s - b[p][2]
                (port if p in to.OUTPUTS else register).extend(delta)
    return dict(min_delay_change_fs=min(port), max_delay_change_fs=max(port),
                max_register_difference_fs=max(map(abs, register)))


def deltas(fs):
    if type(fs) is int:
        require(0 < fs <= 4_000_000, "Invalid common input advance")
        return dict.fromkeys(tp.ORDER[1:], fs)
    require(fs.keys() == set(tp.ORDER[1:]) and all(type(v) is int and abs(v) <= 4_000_000 for v in fs.values()),
            "Expected one signed shift per input")
    return fs


def advance(spec, fs):
    """Apply the same signed advance to both edges at each active input."""
    change = deltas(fs)
    pattern = re.compile(r"^set_input_delay -(rise|fall) -min (-?\d+\.\d{6}) "
                         r"-clock \$clocks \[get_ports \{(\S+)\}\]$", re.M)
    seen = set()

    def shift(match):
        edge, raw, port = match.groups()
        key = edge, port
        require(key not in seen, "Repeated data edge")
        seen.add(key)
        require(port in change, "Unexpected launch")
        value = tc.fs(raw) - change[port]
        return match.group().replace(raw, f"{value / 1_000_000:.6f}")

    changed = pattern.sub(shift, spec)
    require(seen == {(e, p) for e in ("rise", "fall") for p in tp.ORDER[1:]},
            "Expected a bounded early shift on exactly nine inputs")
    return changed


def by_input(values):
    """Reset first, then inputs 0 through 7, in the exact measured pin order."""
    return dict(zip(tp.ORDER[1:], values, strict=True))


def slot_profile(windows, region, jitter, offset):
    """Translate the common selected-slot profiles using the archived timing samples."""
    from timing_slots import SHA, SELECTED, benchmark, envelope

    require(region in ("row", "all") and jitter > 0, "Specify a slot set and pad error")
    slots = benchmark()
    worst = envelope(slots, region == "row")
    moves = dict.fromkeys(tp.ORDER[1:], offset) if type(offset) is int else offset
    require(isinstance(moves, dict), "Expected a common offset or a map by input")
    deltas(moves)
    advances, latest = {}, {}
    for pvt in tc.PVT:
        changes = {}
        for pin in tp.ORDER[1:]:
            start, end = slots[SELECTED][pvt, pin][:2]
            port = windows[pvt][pin]
            require(start == min(port["earliest"]) and end == max(port["latest"]), "Wrong base launch")
            (low, *_), (_, high, *_) = worst[pvt, pin]
            changes[pin] = start - low + jitter - moves[pin]
            latest[pvt + "-" + pin] = high + jitter + moves[pin]
        advances[pvt] = deltas(changes)
    require(max(latest.values()) <= 4_000_000, "Shifted upper bound exceeds setup input constraint")
    return dict(source=SHA, region=region, offset_fs=offset, jitter_fs=jitter,
                advances_fs=advances, latest_fs=latest)


def input_advances(profile, key, default):
    if not profile:
        return default
    pvt, = [p for p in tc.PVT if key.endswith(p) or key.endswith(p + ".sdc")]
    return profile["advances_fs"][pvt]


def forecast(aligned, keys, early, profile=None):
    predictions = {}
    for key in keys:
        text = (aligned / "results" / (key + ".log")).read_text()
        ports = ti.ports(text)
        observed = tc.read_case(text)
        change = deltas(input_advances(profile, key, early))
        worst = min(r[1] for r in observed.values())
        # Signed moves can expose a previously hidden path. Require a
        # witness for the lower bound whenever a port moves later.
        prediction = min(worst, min(ports[p][1] - v for p, v in change.items()))
        if min(change.values()) < 0:
            require(any(h - change.get(q, 0) == prediction for q, h, _ in observed.values())
                    or any(ports[p][1] - v == prediction for p, v in change.items()),
                    "Cannot certify a hidden internal winner")
        predictions[key] = prediction
    return predictions


def shift_error(before, after, ports, new_ports, early, predicted):
    """Exact worst-case and per-launch shifts, allowing unrelated paths to take over."""
    require(before.keys() == after.keys() and ports.keys() == new_ports.keys() == tg.PORTS,
            "Different endpoints or launches")
    change = deltas(early)
    worst = abs(min(row[1] for row in after.values()) - predicted)
    for name, (_, h, s) in ports.items():
        _, x, y = new_ports[name]
        worst = max(worst, abs(y - s), abs(x - h + change.get(name, 0)))
    for pin, (start, h, s) in before.items():
        winner, x, y = after[pin]
        # Translate the old winner for an upper bound. Undo the shift
        # on the new winner for the opposite inequality.
        upper = h - change.get(start, 0)
        lower = h - change.get(winner, 0)
        worst = max(worst, abs(y - s), x - upper, lower - x)
    return worst


def verified_inputs(output, resistance, trial):
    case = read_json(output / "report.json")
    work = tb.directory(case["attempt"])
    review, host, budget, pads = [tb.directory(k) for k in case["inputs"]]
    to.experiment(output, work, review, host, budget, pads, trial, None)
    require(case["results"].keys() == to.PAIRS.keys() and case["proposal"]["choice"] == "keep",
            "Start with a measured output repair")
    original, _ = tg.inputs(work / "timing", review)
    interface_cases, _, _, _ = ti.evidence(host, work / "timing", review, trial)
    route = read_json(review / "report.json")["route"]
    itf.reopen(work, resistance, original, trial, route, interface_cases)
    return work, host, pads


def experiment(output, resistance, assets, trial, out, deps, aligned=None, early=0, rate=5,
               region=None, offset=0):
    require((not region or aligned) and (not offset or region), "Slot or offset without its comparison")
    extra = {}
    require((aligned is None) == (early == 0) and early >= 0, "Supply both aligned reference and early shift")
    work, host, pads = verified_inputs(output, resistance, trial)
    if aligned:
        challenge(work, host, output, resistance, assets, trial, aligned, None, rate=rate)
        windows = read_json(pads / "prediction.json")["forecasts"]["stress"]["ports"]
        if region:
            extra["profile"] = slot_profile(windows, region, early, offset)
        else:
            require(all(max(group[pin]["latest"]) + early <= 4_000_000
                        for group in windows.values() for pin in tp.ORDER[1:]), "Late edge escapes 4 ns budget")
    return challenge(work, host, output, resistance, assets, trial, out, deps, aligned, early, rate=rate, **extra)


def alternate_inputs(resistance, report_sha, out, plan, create):
    """Bind the renamed models to the resistance extraction, including on replay."""
    file_record(resistance, "report.json", report_sha)
    record = read_json(resistance / "report.json")
    file_record(resistance, "extraction/receipt.json", record["extraction"])
    models = read_json(resistance / "extraction/receipt.json")["models"]
    for rc in tc.RC:
        target = out / "inputs" / ("alt-" + rc + ".spef")
        source = resistance / "timing/inputs" / (rc + ".spef")
        sha = models[rc]["extracted_sha256"]
        if create:
            copy_input(source, target, sha)
        else:
            file_record(source.parent, source.name, sha)
        plan["inputs"]["/work/" + target.name] = sha


def challenge(work, host, output, resistance, assets, trial, out, deps, aligned=None, early=0, *, rate=5,
              profile=None):
    """Run or replay after the complete output and wire cases have been verified."""
    values = project(assets, host)
    plan, texts = derive(output, values)
    plan = derate(plan, rate)
    spec = dict(unit="aF", loads=values, derate_pct=rate, output=digest(output / "report.json"),
                resistance=digest(resistance / "report.json"))
    if aligned:
        texts = {k: advance(v, input_advances(profile, k, early)) if k.endswith(".sdc") else v for k, v in texts.items()}
        spec.update(aligned=digest(aligned / "report.json"),
                    predicted_fs=forecast(aligned, [job["name"] for job in plan["tasks"]], early, profile))
        spec.update({"slots": profile} if profile else {"early_fs": early})
    if deps:
        write(out / "prediction.json", spec)
        ti.stage_inputs(out, output, plan)
    require(read_json(out / "prediction.json") == spec, "Changed data or load assumptions")
    for name, text in texts.items():
        target = out / "inputs" / name
        if deps:
            target.write_text(text)
        require(target.read_text() == text, "Different return load constraint")
        plan["inputs"]["/work/" + name] = digest(target)
    alternate_inputs(resistance, spec["resistance"], out, plan, deps is not None)
    if deps:
        write(out / "inputs/plan.json", plan)
        tm.execute(out, deps, digest(out / "inputs/plan.json"))
    sha = digest(out / "inputs/plan.json")
    require(tm.validate_files(out, sha) == plan, "Changed load investigation")
    request, _ = tm.sta.authority(trial)
    edits = tm.stages(work)
    matrix, checks = tm.observations(out, request, edits, PROFILES)
    shifts = {d: compare(matrix, d) for d in DRIVERS}
    select = {}
    for key in matrix:
        log = (out / "results" / (key + ".log")).read_text()
        require(re.findall(r"^\[INFO\] Setting timing derate to: (.+)%$", log, re.M) == [str(rate)],
                "Unexpected macro derate")
        select[key] = sel.arrivals(log)
    window = sel.separation(select, sel.PREPARE)
    print("SPI select", window)
    summary = {}
    for name in PROFILES:
        group = {c: matrix[name + "-" + c] for c in tc.CORNERS}
        totals = tc.summarize(group)
        ports = {c: {p: row[p] for p in to.OUTPUTS} for c, row in group.items()}
        output_timing = tc.summarize(ports)
        summary[name] = dict(all_paths=totals, outputs=output_timing)
        print(name, totals["hold_fs"], totals["setup_fs"], output_timing["hold_fs"], output_timing["setup_fs"])
    report = dict(schema="pinwheel.return-load.v1", attempt=work.name, plan=sha, changes=shifts, derate_pct=rate,
                  prediction=digest(out / "prediction.json"), qualified_timing=False,
                  scenarios=summary, matrix=tc.matrix_hash(matrix), select=select, separation=window,
                  violations=max(v["violations"] for x in checks.values() for v in x["limits"].values()),
                  pulse_ns=min(x["pulse_ns"] for x in checks.values()),
                  logs={k: x["log_sha256"] for k, x in checks.items()})
    if aligned:
        errors = {}
        for key, points in matrix.items():
            old, new = [(d / "results" / (key + ".log")).read_text() for d in (aligned, out)]
            errors[key] = shift_error(tc.read_case(old), points, ti.ports(old), ti.ports(new),
                                      input_advances(profile, key, early), spec["predicted_fs"][key])
        report.update({"slots": profile} if profile else {"early_fs": early})
        report["max_shift_error_fs"] = max(errors.values())
        print("Worst early-launch error (fs)", report["max_shift_error_fs"])
    if deps:
        write(out / "report.json", report)
    require(read_json(out / "report.json") == report, "Different load result")
    require(not aligned or report["max_shift_error_fs"] <= 5, "Launch response escaped the predicted window")
    require(all(0 < r["min_delay_change_fs"] and r["max_register_difference_fs"] <= 5 for r in shifts.values()),
            "Load change did not reach all ports or affected registers")
    require(not report["violations"] and report["pulse_ns"] > 0, "Electrical or pulse limit exceeded")
    return tc.summarize(matrix)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("output", "resistance", "tag"):
        parser.add_argument("--" + name, required=True)
    for name in ("assets", "trial"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--deps", type=Path, help="Run local tests. Omit to recheck prior measurements.")
    parser.add_argument("--guard-fs", type=int, default=0)
    parser.add_argument("--derate-pct", type=int, default=5, choices=(5, 6),
                        help="Macro derating only. The parent projection stays at 5 percent.")
    parser.add_argument("--aligned", help="Reopen these unshifted loaded outputs before testing --early-ps")
    parser.add_argument("--early-ps", type=int, default=0, help="Advance every reset and data input by this amount")
    parser.add_argument("--slots", choices=("row", "all"), help="Apply the slot spread as well as --early-ps")
    launch = parser.add_mutually_exclusive_group()
    launch.add_argument("--offset-ps", type=int, default=0, help="Nominal data and reset offset for --slots")
    launch.add_argument("--offsets-ps", type=int, nargs=9, metavar="PS",
                        help="Nominal --slots offsets for rst_n then ui_in[0] through ui_in[7]")
    args = parser.parse_args()
    require(args.guard_fs >= 0, "Negative guard")
    offset = args.offset_ps * 1000
    if args.offsets_ps:
        require(args.slots, "Individual launch offsets need a slot scope")
        offset = by_input([v * 1000 for v in args.offsets_ps])
    totals = experiment(tb.directory(args.output), tb.directory(args.resistance), args.assets.resolve(strict=True),
                        args.trial.resolve(strict=True), tc.fresh(args.tag) if args.deps else tb.directory(args.tag),
                        args.deps.resolve(strict=True) if args.deps else None,
                        tb.directory(args.aligned) if args.aligned else None, args.early_ps * 1000,
                        args.derate_pct, args.slots, offset)
    print(totals)
    require(min(totals["hold_fs"], totals["setup_fs"]) >= args.guard_fs, "Missed the requested timing reserve")
