"""Census of guard-03's tied RESET_B networks and extracted transient test cases.

Four D captures exercise isolated receivers following a supply ramp. The
public rst_n signal is logic in front of the D inputs, not RESET_B.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import math
import re

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from timing_closure import fresh
import submission_guard_spice as spice
import submission_guard_activity as activity
from submission_guard_power import SPEF, local
from submission_precheck import CURRENT, GUARD, GUARD_VIEWS
from timing_load import networks

EXTRACTIONS = {
    "MAX": "3010c9c92e73dd862d6fa5f3e5e3abea336a9f9891bb903e1762b282255dc46e",
    "TYP": SPEF,
    "MIN": "8a359735f92eb80a67d702df715b02447f929613342b0427a2db538a522cfa6b",
}
TIE = "sg13cmos5l_tiehi"
DFF = "sg13cmos5l_dfrbpq_1"
PIN_PF = 0.00643  # same rounded Liberty maximum as timing_measure.reset_loads
HISTOGRAM = {1: 1505, 2: 98, 3: 91, 4: 112, 5: 203, 6: 275, 7: 136}


def terminals(instances):
    """Exact driver and sink sets from the routed inventory, before parsing the SPEF."""
    sinks = defaultdict(set)
    drivers = {}
    for cell, item in instances.items():
        pins = item["terminals"]
        if "RESET_B" in pins:
            pin = pins["RESET_B"]
            require(item["master"] == DFF and pin["direction"] == "INPUT", "Wrong receiver")
            sinks[pin["net"]].add(cell)
        if item["master"] == TIE:
            pin = pins["L_HI"]
            require(pin["direction"] == "OUTPUT" and pin["net"] not in drivers, "Wrong tie source")
            drivers[pin["net"]] = cell
    return {n: (drivers[n], loads) for n, loads in sinks.items()}


def network(name, wire, body, names, expected):
    """Root a resistor tree and ground remote coupling plates for the quiet-wire model."""
    connection, rest = body.strip().split("*CAP\n")
    cap, resist = rest.split("*RES\n")
    lines = connection.strip().splitlines()
    require(lines[0] == "*CONN", "Missing reset connection list")
    source, receivers = {}, {}
    for row in lines[1:]:
        marker, pin, direction, key, master = row.split()
        inst, terminal = pin.split(":")
        require(marker == "*I" and key == "*D" and inst.startswith("*")
                and pin not in source and pin not in receivers, "Wrong reset terminal")
        if (terminal, direction, master) == ("L_HI", "O", TIE):
            source[pin] = names[inst[1:]]
        else:
            require((terminal, direction, master) == ("RESET_B", "I", DFF), "Wrong reset load")
            receivers[pin] = names[inst[1:]]
    root, = source
    require((source[root], set(receivers.values())) == expected and len(receivers) == len(expected[1])
            and 1 <= len(receivers) <= 7, "SPEF and reset inventory disagree")
    adjacent = defaultdict(list)
    resistors = []
    for i, line in enumerate(resist.splitlines(), 1):
        j, a, b, r = line.split()
        value = float(r)
        require(i == int(j) and a != b and 0 < value < math.inf, "Invalid resistor")
        adjacent[a].append((b, value))
        adjacent[b].append((a, value))
        resistors.append([a, b, value])
    require(source.keys() | receivers.keys() <= adjacent.keys() and len(adjacent) == 1 + len(resistors),
            "Non-tree reset net or isolated terminal")
    grounded = dict.fromkeys(adjacent, 0.)
    coupling = 0.
    seen = set()
    for i, line in enumerate(cap.strip().splitlines(), 1):
        j, *plates, c = line.split()
        value = float(c)
        require(i == int(j) and 1 <= len(plates) <= 2 and len(set(plates)) == len(plates)
                and 0 <= value < math.inf, "Invalid capacitor")
        node, = [p for p in plates if p in adjacent]
        grounded[node] += value
        if len(plates) == 2:
            coupling += value
        else:
            require(node not in seen, "Repeated ground capacitance")
            seen.add(node)
    require(seen == adjacent.keys() and math.isclose(math.fsum(grounded.values()), wire, rel_tol=1e-5),
            "SPEF capacitance does not reconcile")
    parent = {root: None}
    order = [root]
    distance = {root: 0.}
    for a in order:
        for b, r in adjacent[a]:
            if b != parent[a]:
                require(b not in parent, "Loop in reset tree")
                parent[b] = a
                distance[b] = distance[a] + r
                order.append(b)
    require(len(order) == len(adjacent), "Disconnected reset tree")
    # Elmore delay for ranking only. Actual transistor input devices replace
    # these linear pin loads in the simulator. Ohm times pF gives ps.
    below = {a: c + (PIN_PF if a in receivers else 0.) for a, c in grounded.items()}
    moment = {root: 0.}
    for a in reversed(order[1:]):
        below[parent[a]] += below[a]
    for a in order[1:]:
        prev = parent[a]
        moment[a] = moment[prev] + (distance[a] - distance[prev]) * below[a]
    summary = dict(net=name, driver=source[root], fanout=len(receivers), wire_pf=wire, coupling_pf=coupling,
                   load_pf=wire + PIN_PF * len(receivers), max_ohm=max(distance[x] for x in receivers),
                   elmore_ps=max(moment[x] for x in receivers))
    return dict(summary=summary, root=root, receivers=receivers, caps_pf=grounded, resistors=resistors)


def census(text, expected):
    names = {i: n.replace("\\", "") for i, n in re.findall(r"^\*(\d+) (\S+)$", text, re.M)}
    trees = {}
    for n, cap, body in networks(text):
        if ":RESET_B I" in body or n in expected:
            require(n in expected and n not in trees, "Unexpected or duplicate reset network")
            trees[n] = network(n, float(cap), body, names, expected[n])
    rows = [tree["summary"] for tree in trees.values()]
    require(trees.keys() == expected.keys() and Counter(v["fanout"] for v in rows) == HISTOGRAM
            and all(v["load_pf"] < 0.3 for v in rows), "Changed reset census or over default pin load")
    shared = [v for v in rows if v["fanout"] > 1]
    worst = {k: max(shared, key=lambda row: (row[k], row["net"]))
             for k in ("load_pf", "max_ohm", "elmore_ps", "coupling_pf")}
    worst["fanout"] = max(shared, key=lambda row: (row["fanout"], row["load_pf"], row["net"]))
    return rows, {k: trees[row["net"]] for k, row in worst.items()}


def extract():
    expected = terminals(activity.inventory()["instances"])
    root = local(GUARD) / "timing/inputs"
    rows, worst, selected = {}, {}, {}
    for corner, sha in EXTRACTIONS.items():
        path = corner + ".spef"
        file_record(root, path, sha)
        rows[corner], peaks = census((root / path).read_text(), expected)
        worst[corner] = {k: v["summary"] for k, v in peaks.items()}
        if corner == "MAX":
            for v in peaks.values():
                selected[v["summary"]["net"]] = v
        file_record(root, path, sha)
    return rows, worst, selected


CORNER = {"ss": (1.08, 125), "tt": (1.20, 25), "ff": (1.32, -40)}


def cells(path):
    library = path.read_text()
    circuits = []
    for master, ports, devices in ((TIE, "L_HI VDD VSS", 4), (DFF, "Q CLK D RESET_B VDD VSS", 32)):
        block, = re.findall(r"^\.subckt " + master + " " + ports + r"\n.*?^\.ends$", library, re.M | re.S)
        require(len(block.splitlines()) == devices + 2 and block.count(" sg13_lv_") == devices, "Changed schematic")
        circuits.append(block)
    return "\n".join(circuits)


def deck(tree, corner, circuits):
    """Preserve each extracted branch, attaching the actual MOS receiver at every sink."""
    v, t = CORNER[corner]
    net = tree["summary"]["net"]
    targets = sorted(tree["receivers"])
    nodes = {node: f"r{i}" for i, node in enumerate(sorted(tree["caps_pf"]))}
    outputs = [f"q{i}" for i in range(len(targets))]
    signals = ["supply", "clock", "data", nodes[tree["root"]], *(nodes[x] for x in targets), *outputs]
    lines = [f"Pinwheel {net} {corner}", f".lib /pdk/ngspice/models/cornerMOSlv.lib mos_{corner}", circuits,
             f".temp {t}", f"Vpower supply 0 PWL(0 0 10n {v})", f"Vclk clock 0 PULSE(0 {v} 20n 100p 100p 9.9n 20n)",
             f"Vin data 0 PULSE(0 {v} 35n 100p 100p 19.9n 40n)", f"Xtie {nodes[tree['root']]} supply 0 {TIE}"]
    for i, (a, b, ohms) in enumerate(tree["resistors"]):
        lines.append(f"R{i} {nodes[a]} {nodes[b]} {ohms:.14g}")
    for a, pf in tree["caps_pf"].items():
        if pf > 0:
            lines.append(f"C{nodes[a]} {nodes[a]} 0 {pf:.14g}p")
    for i, target in enumerate(targets):
        lines += [f"Xff{i} {outputs[i]} clock data {nodes[target]} supply 0 {DFF}", f"Cq{i} {outputs[i]} 0 5f"]
    lines += [".tran 20p 90n 0 20p", ".end"]
    return {"circuit.cir": "\n".join(lines) + "\n", "vectors.txt": " ".join(f"v({s})" for s in signals) + "\n"}


def stage(out, deps):
    library = cells(spice.technology(deps) / spice.CELLS)
    rows, peaks, selected = extract()
    write(out / "trees.json", selected)
    write(out / "census.json", rows)
    jobs = {}
    for name, tree in selected.items():
        for corner in CORNER:
            key = name + "-" + corner
            folder = out / key
            folder.mkdir()
            for path, body in deck(tree, corner, library).items():
                (folder / path).write_text(body)
            jobs[key] = {path: digest(folder / path) for path in ("circuit.cir", "vectors.txt")}
    return peaks, jobs


def samples(rows, fanout, v):
    """Require full time coverage and inspect all pins, clock pulses and sampled Q intervals."""
    require(rows and rows[0][0] == 0 and abs(rows[-1][0] - 90e-9) < 1e-15
            and all(0 < b[0] - a[0] <= 20.001e-12 for a, b in zip(rows, rows[1:])), "Incomplete transient")
    last_low, minimum, clk, captures, rising, falling = -1, math.inf, False, [0] * 4, [], []
    for i, row in enumerate(rows):
        require(len(row) == 5 + 2 * fanout and all(map(math.isfinite, row)), "Invalid waveform")
        sec, supply, clock, data, driver = row[:5]
        time = sec * 1e9
        require(abs(supply - v * min(time / 10., 1.)) < 1e-6, "Wrong supply ramp")
        pins, q = row[5:5 + fanout], row[5 + fanout:]
        if min(pins) < 0.90 * v:
            last_low = i
        if time >= 19:
            minimum = min(minimum, min(pins) / v)
            require(driver > 0.90 * v, "Tie-high source fell")
        if clk != (clock >= v / 2):
            clk = not clk
            (rising if clk else falling).append(time)
        for edge, value in enumerate((0, 1, 0, 1)):
            delay = time - 20 * (edge + 1)
            if -1 <= delay <= 1:
                require(abs(data - value * v) <= 1e-6, "Missing D stimulus")
            if 4 <= delay <= 9:
                require(all(abs(x - value * v) < 0.10 * v for x in q), "DFF captured the wrong value")
                captures[edge] += 1
    require(len(rising) == 4 and all(abs(t - (20.05 + 20 * i)) < 0.021 for i, t in enumerate(rising))
            and len(falling) == 3 and all(abs(t - (30.05 + 20 * i)) < 0.021 for i, t in enumerate(falling)),
            "Unexpected clock edges")
    require(min(captures) >= 249 and 0 <= last_low < len(rows) - 1 and minimum >= 0.90
            and rows[last_low + 1][0] < 19e-9, "Reset or capture failed")
    return dict(samples=len(rows), captures=4 * fanout, settled90_ns=rows[last_low + 1][0] * 1e9,
                minimum_active_ratio=minimum, rising_ns=rising)


def measure(out, key, fanout):
    name, corner = key.split("-")
    voltage, temperature = CORNER[corner]
    folder = out / key
    log = (folder / "ngspice.log").read_text()
    waves = (folder / "wave.txt").read_text().splitlines()
    vectors = (folder / "vectors.txt").read_text().split()
    require(log.count("ngspice-42 shared library") == 1 and f"Circuit: pinwheel {name} {corner}" in log
            and f"Doing analysis at TEMP = {temperature:.6f}" in log and log.count("No. of Data Rows") == 1
            and f"No. of Data Rows : {len(waves) - 1}\n" in log
            and log.strip().endswith("PINWHEEL_SPICE_COMPLETED " + key)
            and not re.search("error|fatal|failed|aborted|warning|singular|too small", log, re.I),
            "ngspice analysis was incomplete")
    require(waves[0].split() == ["time", *vectors], "Unexpected waveform order")
    result = samples([list(map(float, line.split())) for line in waves[1:]], fanout, voltage)
    return dict(result, wave=digest(folder / "wave.txt"), log=digest(folder / "ngspice.log"))


def report(out, deps):
    request = read_json(out / "request.json")
    executable = read_json(out / "execution.json")
    require(executable["status"] == "completed" and executable["exit_code"] == 0
            and executable["container_termination"]["status"] == "absent" and spice.IMAGE in executable["argv"],
            "Unsuccessful simulation")
    library = cells(spice.technology(deps) / spice.CELLS)
    rows, peaks, selected = extract()
    require(read_json(out / "trees.json") == selected and read_json(out / "census.json") == rows,
            "Reset evidence changed")
    jobs, results = {}, {}
    for name, tree in selected.items():
        for corner in CORNER:
            key = name + "-" + corner
            folder = out / key
            jobs[key] = {}
            for path, content in deck(tree, corner, library).items():
                require((folder / path).read_text() == content, "Extracted circuit changed")
                jobs[key][path] = digest(folder / path)
            results[key] = measure(out, key, tree["summary"]["fanout"])
    tools = local(request["tools"])
    require(request == inputs(out, tools, spice.runtime(tools), peaks, jobs), "Different transient inputs")
    return dict(schema="pinwheel.guard-reset.v1", design=GUARD, pins=GUARD_VIEWS, inventory=activity.INVENTORY,
                request=digest(out / "request.json"), execution=digest(out / "execution.json"),
                log=digest(out / "container.log"), networks=len(rows["MAX"]),
                fanout={str(k): v for k, v in HISTOGRAM.items()},
                pins_checked=sum(k * n for k, n in HISTOGRAM.items()), shared=sum(HISTOGRAM.values()) - HISTOGRAM[1],
                peaks=peaks, results=results, coupling_held_quiet=True, ramp_ns=10, first_edge_ns=20, q_load_ff=5,
                fanout_qualified=False, chip_startup_qualified=False, qualified=False)


def inputs(out, tools, compiled, peaks, jobs):
    return dict(schema="pinwheel.guard-reset-input.v1", design=GUARD, pins=GUARD_VIEWS, pdk=CURRENT.pdk,
                spef=EXTRACTIONS, inventory=activity.INVENTORY, cells=spice.CELL_HASH, models=spice.MODELS,
                tools=tools.name, runtime=compiled, worker=digest(spice.WORKER), peaks=peaks, jobs=jobs,
                trees=digest(out / "trees.json"), census=digest(out / "census.json"))


def run(out, deps, tools):
    compiled = spice.runtime(tools)
    peaks, jobs = stage(out, deps)
    request = inputs(out, tools, compiled, peaks, jobs)
    write(out / "request.json", request)
    spice.run(out, deps, tools)
    require(spice.runtime(tools) == compiled and digest(spice.WORKER) == request["worker"], "Simulator changed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--deps", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--runtime")
    mode.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    dependencies = args.deps.resolve(strict=True)
    if args.verify:
        target = local(args.tag)
        result = report(target, dependencies)
        require(read_json(target / "report.json") == result, "Reset readback mismatch")
    else:
        target = fresh(args.tag)
        run(target, dependencies, local(args.runtime))
        result = report(target, dependencies)
        write(target / "report.json", result)
    for case, sample in result["results"].items():
        print(case, sample["captures"], "captures, all sinks above 90% by", sample["settled90_ns"],
              "ns, minimum fraction after 19 ns", sample["minimum_active_ratio"])
