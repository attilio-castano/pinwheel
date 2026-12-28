"""Try reset chains on the real netlist before placing them.

This is a sizing estimate, not extraction. Keep the existing SPEF up to
the first new cell and beyond input2. Model only new wires as lumped pi
sections. Compare the unmodified control to the saved direct observations.
"""
import argparse
from pathlib import Path
import re

from streaming_8x4_tt_rehearsal import digest, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_interface as ti
import timing_measure as tm

CELLS = {"b": "buf_1", **{str(i): f"dlygate4sd{i}_1" for i in (1, 2, 3)}}
CHAINS = ("base", "31", "13", "22", "3b", "b3", "3bb", "b3b", "bb3")
# Rounded from the two bit-0 segments, and deliberately use opposite
# wire estimates for the fast hold and slow setup stress. Units pF, ohm.
CORNERS = {"MIN-" + tc.PVT[0]: (0.001, 13), "MAX-" + tc.PVT[1]: (0.0031, 50)}
PREFIX = "sg13cmos5l_"


def netlist(base, kinds):
    target = "sg13cmos5l_buf_1 input2 (.A(rst_n),\n    .X(net2));"
    require(base.count(target) == 1 and "trial_reset_" not in base, "Unexpected reset input")
    src, lines = "rst_n", []
    for i, kind in enumerate(kinds):
        dst = f"trial_reset_wire_{i}"
        lines.extend([f"wire {dst};", f"{PREFIX}{kind} trial_reset_{i} (.A({src}), .X({dst}));"])
        src = dst
    return base.replace(target, "\n ".join([*lines, target.replace("rst_n", src)]))


def spef(base, kinds, cap, resistance):
    """Retain input2:X and relabel all occurrences of input2:A, including coupling peers."""
    require("*C_UNIT 1 PF\n*R_UNIT 1 OHM" in base and base.count("*PORTS\n") == 1 and
            "trial_reset_" not in base and not re.search(r"^\*\d{7,} ", base, re.M), "Unexpected parasitic map")
    old, = re.findall(r"^(\*\d+) input2$", base, re.M)
    prior = f"*I {old}:A I *D {PREFIX}buf_1"
    require(base.count(prior) == 1 and "*P rst_n I\n" + prior in base, "Missing single reset load")
    ids = [f"*{1000000 + i}" for i in range(len(kinds))]
    base = base.replace(prior, f"*I {old}:A I *D {PREFIX}{kinds[0]}").replace(old + ":A", ids[0] + ":A")
    names, sections = [], []
    for i, (cell, kind) in enumerate(zip(ids, kinds, strict=True)):
        net = f"*{2000000 + i}"
        names.extend([f"{net} trial_reset_wire_{i}", f"{cell} trial_reset_{i}"])
        sink, master = (ids[i + 1], kinds[i + 1]) if i + 1 < len(ids) else (old, "buf_1")
        sections.extend([f"*D_NET {net} {cap}", "*CONN", f"*I {cell}:X O *D {PREFIX}{kind}",
                         f"*I {sink}:A I *D {PREFIX}{master}", "*CAP",
                         f"1 {cell}:X {cap/2}", f"2 {sink}:A {cap/2}", "*RES",
                         f"1 {cell}:X {sink}:A {resistance}", "*END"])
    return base.replace("*PORTS\n", "\n".join([*names, "*PORTS\n"])) + "\n" + "\n".join(sections) + "\n"


def stage(host, out, create):
    source = read_json(host / "inputs/plan.json")
    paths = {t["name"]: t for t in source["tasks"]}
    tasks = []
    plan = dict(source, tasks=tasks)
    if create:
        ti.stage_inputs(out, host, plan)
    root = out / "inputs"

    def store(name, data):
        path = root / name
        if create:
            path.write_text(data)
        require(path.read_text() == data, "Different reset model")
        plan["inputs"]["/work/" + name] = digest(path)
        return "/work/" + name

    design = (root / "implemented.v").read_text()
    models = {c: (root / (c.split("-")[0] + ".spef")).read_text() for c in CORNERS}
    for choice in CHAINS:
        kinds = [] if choice == "base" else [CELLS[k] for k in choice]
        if kinds:
            net = store(f"reset-{choice}.v", netlist(design, kinds))
        for corner, (cap, res) in CORNERS.items():
            prev = paths["edge-" + corner]
            env = prev["env"].copy()
            require(env["CURRENT_NL"] == "/work/implemented.v" and env["_SDC_IN"] == "/work/edge.sdc" and
                    env["_CURRENT_SPEF_BY_CORNER"] == "/work/" + corner.split("-")[0] + ".spef", "Wrong corner")
            if kinds:
                model = store(f"reset-{choice}-{corner}.spef", spef(models[corner], kinds, cap, res))
                env.update(CURRENT_NL=net, _CURRENT_SPEF_BY_CORNER=model)
            tasks.append(dict(prev, name=choice + "-" + corner, env=env))
    return plan


def experiment(work, review, host, out, trial, deps):
    _, _, before, _ = ti.evidence(host, work / "timing", review, trial)
    plan = stage(host, out, deps is not None)
    if deps:
        write(out / "inputs/plan.json", plan)
        tm.execute(out, deps, digest(out / "inputs/plan.json"))
    sha = digest(out / "inputs/plan.json")
    require(tm.validate_files(out, sha) == plan, "Changed reset chain trial")
    results, logs = {}, {}
    for choice in CHAINS:
        rows = {}
        for corner in CORNERS:
            key = choice + "-" + corner
            path = out / "results" / (key + ".log")
            logs[key] = digest(path)
            text = path.read_text()
            tm.annotations(text)
            case, ports = tc.read_case(text), ti.ports(text)
            old = before["edge-" + corner]
            if choice == "base":
                require(ports == old, "Control differs from real design")
            end, hold, setup = ports["rst_n"]
            require(end in case and case[end][1] <= hold + 5, "Unexpected reset destination")
            rows[corner] = dict(hold=hold, setup=setup, gain=hold - old["rst_n"][1],
                                cost=old["rst_n"][2] - setup)
        results[choice] = rows
        print(choice, *[(r["gain"], r["cost"], r["setup"]) for r in rows.values()])
    record = dict(schema="pinwheel.reset-estimate.v1", attempt=work.name, host=digest(host / "report.json"),
                  plan=sha, logs=logs, results_fs=results, qualified_timing=False, routed=False)
    if deps:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Changed chain estimates")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("attempt", "review", "interface", "tag"):
        parser.add_argument("--" + key, required=True)
    parser.add_argument("--trial", type=Path, required=True)
    parser.add_argument("--deps", type=Path, help="Run the offline timer. Omit to replay.")
    args = parser.parse_args()
    experiment(tb.directory(args.attempt), tb.directory(args.review), tb.directory(args.interface),
               tc.fresh(args.tag) if args.deps else tb.directory(args.tag), args.trial.resolve(strict=True),
               args.deps.resolve(strict=True) if args.deps else None)
