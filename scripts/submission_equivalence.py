"""Compare the frozen RTL and released netlist across the complete register boundary.

The only correspondence assumption is the explicitly checked bijection of
present-state bits. All 19 external inputs and all state bits are free. ABC
compares next state, the public outputs and each clock and reset pin by name.
"""
import argparse
import json
from pathlib import Path
import re

from process_group import run_captured
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_mapped_flow import quoted
from streaming_tt_signoff import write
from submission_package import RTL, inputs
from submission_precheck import FROZEN, GUARD, PDK, ROOT, TOP, add_design, view_hashes

INSTANCES = {FROZEN: 98904, GUARD: 100853}

LIBERTY = "sg13cmos5l_stdcell_typ_1p20V_25C.lib"
LIB_SHA = "34163f3e7de9f854afac57332ba06f1739b78e7ac35660a8a5ddd39c570124ad"
FLOP = "sg13cmos5l_dfrbpq_1"
BITS = 6039
IN = {"clk": 1, "ena": 1, "rst_n": 1, "ui_in": 8, "uio_in": 8}
OUT = {"uo_out": 8, "uio_out": 8, "uio_oe": 8}
CONTROLS = ("next", "clockpins", "resetpins", "uo_out")
INITIAL = {
    # HALT is word 2. Each empty queue slot has its default valid-bit count 32.
    ("engine.core.r_current_word", 1): "defaults",
    **{(f"engine.core.r_{kind}_bits{slot}", 5): "defaults" for kind in ("rx", "tx") for slot in range(2)},
    ("engine.frontend.r_csn_prev", 0): "ui_in[0]",
    ("engine.frontend.r_sck_prev", 0): "ui_in[1]",
}


def check_ff(lib):
    # The raw gate cut below removes only this single-output positive-edge
    # primitive. Check its pinned Boolean convention before cutting the graph.
    cell = lib.read_text().split(f"  cell ({FLOP}) {{\n")
    require(len(cell) == 2, "Wrong register library")
    body = cell[1].split("\n  cell (", 1)[0]
    normalized = " ".join(body.split())
    require(re.findall(r"ff \(IQ,IQN\) \{ ([^}]+) \}", normalized) ==
            ['clear : "!RESET_B"; clocked_on : "CLK"; next_state : "D";']
            and 'pin (Q) { direction : "output"; function : "IQ";' in normalized,
            "Unexpected sequential primitive semantics")


def cut(module, gates, *, width_expected=BITS, instances_expected=98904):
    """Remove DFFs only. Preserve every other cell and the original net IDs."""
    ports = module["ports"]
    require(ports.keys() == IN.keys() | OUT.keys() and all(
        p["direction"] == ("input" if n in IN else "output") and len(p["bits"]) == (IN | OUT)[n]
        for n, p in ports.items()), "Unexpected module interface")
    cells, state = module["cells"], {}
    if gates:
        require(len(cells) == instances_expected, "Wrong gate instance inventory")
    for name in tuple(cells):
        cell = cells[name]
        if cell["type"] != (FLOP if gates else "$dff"):
            continue
        pins = cells.pop(name)["connections"]
        width = len(pins["Q"])
        require(pins.keys() == ({"Q", "D", "CLK", "RESET_B"} if gates else {"Q", "D", "CLK"})
                and len(pins["D"]) == width and len(pins["CLK"]) == 1, "Unexpected DFF pins")
        if gates:
            require(width == len(pins["RESET_B"]) == 1, "Unexpected gate DFF width")
        else:
            require(cell["parameters"]["CLK_POLARITY"] == "1" and pins["CLK"] == ports["clk"]["bits"],
                    "Unexpected RTL clock")
        for q, d in zip(pins["Q"], pins["D"], strict=True):
            require(type(q) is int and q not in state, "Duplicate register driver")
            state[q] = (d, pins["CLK"][0], pins.get("RESET_B", ["1"])[0], name)
    require(len(state) == width_expected, "Incomplete register cut")
    aliases = {q: [] for q in state}
    for name, net in module["netnames"].items():
        if net["hide_name"]:
            continue
        for i, bit in enumerate(net["bits"]):
            if bit in state:
                require(not net.get("upto"), "Review ascending state vectors")
                aliases[bit].append((name, i + net.get("offset", 0)))
    return state, aliases


def pair(rtl, gates):
    """Every physical Q must have at least one unambiguous RTL net alias."""
    basis = {}
    for q, names in rtl.items():
        for label in names:
            require(label not in basis, "Duplicate RTL alias")
            basis[label] = q
    matched = {}
    for q, names in gates.items():
        labels = sorted(n for n in names if n in basis)
        candidates = {basis[n] for n in labels}
        require(len(candidates) == 1, "Missing or ambiguous register match")
        ref = candidates.pop()
        require(ref not in matched, "Non-injective register mapping")
        matched[ref] = (q, labels[0])
    require(matched.keys() == rtl.keys(), "Missing RTL register")
    return sorted((label, ref, q) for ref, (q, label) in matched.items())


def expose(module, state, order):
    require(len(order) == len(state) and set(order) == state.keys(), "Incomplete state order")
    module["attributes"].pop("top", None)
    for index, name in enumerate(("next", "clockpins", "resetpins", "present")):
        data = order if name == "present" else [state[q][index] for q in order]
        require(name not in module["netnames"] and name not in module["ports"], "Cut port collision")
        module["ports"][name] = dict(direction="input" if name == "present" else "output", bits=data)
        module["netnames"][name] = dict(bits=data, hide_name=0, attributes={})


def build_cuts(out, *, instances_expected=98904):
    modules = [read_json(out / f"{key}.json")["modules"][TOP] for key in ("rtl", "netlist")]
    rtl, src = cut(modules[0], False)
    gates, dst = cut(modules[1], True, instances_expected=instances_expected)
    matching = pair(src, dst)
    pairs = [dict(index=i, alias=list(label), rtl_q=a, gate_q=b, instance=gates[b][3])
             for i, (label, a, b) in enumerate(matching)]
    write(out / "state.json", dict(schema="pinwheel.register-pairing.v1", pairs=pairs))
    for index, (name, state) in enumerate((("gold", rtl), ("gate", gates))):
        module = modules[index]
        expose(module, state, [row[index + 1] for row in matching])
        with (out / f"{name}.json").open("x") as f:
            json.dump(dict(modules={name: module}), f)


def names(widths):
    return {name if width == 1 else f"{name}[{i}]" for name, width in widths.items() for i in range(width)}


def check_blif(text, name, *, pin_widths=None):
    """Reject black boxes, floating aliases, undefined fanin and omitted outputs."""
    if pin_widths is None:
        pin_widths = dict(IN, present=BITS), dict(OUT, next=BITS, clockpins=BITS, resetpins=BITS)
    ports = {".inputs": names(pin_widths[0]), ".outputs": names(pin_widths[1])}
    drivers, used = set(), set()
    expected = ports[".outputs"]
    require(text.count("\n.model ") == text.count("\n.end\n") == 1 and f"\n.model {name}\n" in text,
            "Unexpected combinational model")
    for line in text.splitlines():
        if not line.startswith("."):
            continue
        kind, *bits = line.split()
        if kind in ports:
            require(len(bits) == len(set(bits)) and set(bits) == ports.pop(kind), "Changed cut interface")
            if kind == ".inputs":
                drivers.update(bits)
        elif kind == ".names":
            require(bits and bits[-1] not in drivers, "Multiple BLIF drivers")
            drivers.add(bits[-1])
            used.update(bits[:-1])
        else:
            require(kind in (".model", ".end"), "Non-Boolean BLIF primitive")
    require(not ports and "$undef" not in used and used | expected <= drivers, "Undriven Boolean cone")


def invert_terminal(text, label):
    # Flip one terminal alias, retaining the original BLIF, its driver and
    # the other outputs. The comparator must identify exactly this output.
    pattern = r"^(\.names \S+ " + re.escape(label) + r"\[0\]\n)1 1$"
    changed, count = re.subn(pattern, r"\g<1>0 1", text, flags=re.M)
    require(count == 1, "Expected a single output buffer for the comparator control")
    return changed


def verdict(log, control=None):
    require(not re.search(r"(?im)^(?:warning|error|fatal)\b", log) and log.count("Networks are ") == 1,
            "Incomplete or ambiguous ABC result")
    if control is None:
        require(re.search(r"^Networks are equivalent\. +Time = +[\d.]+ sec\s*$", log, re.M),
                "ABC did not establish equivalence")
    else:
        failed = re.findall(r"^Verification failed for at least 1 outputs: +(\S+)$", log, re.M)
        require("Networks are NOT EQUIVALENT" in log and failed == [control + "[0]"],
                "ABC missed the deliberate output change")


def reset_top(name, mapping):
    positions = {tuple(row["alias"]): row["index"] for row in mapping}
    require(len(positions) == len(mapping) == BITS and set(positions.values()) == set(range(BITS))
            and INITIAL.keys() <= positions.keys(), "Missing reset state aliases")
    assignments = "\n".join(f"    expected[{positions[key]}] = {expr};" for key, expr in INITIAL.items())
    return f"""module boot(input clk, ena, rst_n, defaults, input [7:0] ui_in, uio_in,
               input [{BITS-1}:0] present, output valid);
  wire [{BITS-1}:0] next, clockpins, resetpins;
  wire [7:0] uo_out, uio_out, uio_oe;
  {name} dut(.*);
  reg [{BITS-1}:0] expected;
  always @* begin
    expected = '0;
{assignments}
  end
  assign valid = (clockpins == {{{BITS}{{clk}}}}) && (&resetpins) &&
                 ((ena && rst_n) || (next == expected && {{uo_out, uio_out, uio_oe}} == 0));
endmodule
"""


def reset_verdict(log):
    require(re.findall(r"^SAT proof finished - .*?$", log, re.M) == [
        "SAT proof finished - no model found: SUCCESS!", "SAT proof finished - model found: FAIL!"],
        "Expected the reset proof followed by a counterexample to zero defaults")


def reset_check(out, yosys, lib):
    """Establish the inductive base for independent arbitrary binary start states."""
    mapping = read_json(out / "state.json")["pairs"]
    for name in ("gold", "gate"):
        stem = "reset-" + name
        (out / (stem + ".sv")).write_text(reset_top(name, mapping))
        commands = [] if name == "gold" else ["read_liberty -ignore_miss_func " + quoted(lib)]
        commands.extend([f"read_json {name}.json", f"read_verilog -sv {stem}.sv", "hierarchy -check -top boot",
                         "proc", "flatten", "check -assert", "opt", "check -assert",
                         "sat -timeout 120 -verify -set defaults 1 -prove valid 1",
                         "sat -timeout 120 -falsify -set defaults 0 -prove valid 1 -show ena,rst_n,ui_in"])
        (out / (stem + ".ys")).write_text("\n".join(commands) + "\n")
        result = run_captured([str(yosys), "-Q", "-T", "-s", stem + ".ys"], cwd=out,
                              timeout=300, log_path=out / (stem + ".log"))
        require(result.returncode == 0 and "Warning:" not in result.stdout + result.stderr,
                f"Review Yosys {stem} log")
        reset_verdict(result.stdout)


def import_designs(src, netlist, lib):
    return ["read_verilog -sv " + " ".join(quoted(src / n) for n in RTL),
            "hierarchy -check -top " + TOP, "proc", "flatten", "check -assert", "write_json rtl.json",
            "design -reset", "read_liberty -lib " + quoted(lib),
            "read_verilog -sv " + quoted(netlist),
            "hierarchy -check -top " + TOP, "check -assert", "write_json netlist.json"]


def boolean_model(name):
    return ["flatten", "check -assert", "opt_clean -purge", "opt -full", "techmap", "opt -full", "aigmap",
            "opt_clean", "check -assert", "stat", f"write_blif -noalias {name}.blif", "design -reset"]


def commands(candidate, lib):
    return model_commands(candidate / "src", candidate / "release" / (TOP + ".v"), lib)


def model_commands(src, netlist, lib):
    # Resolve all used cell types in the second pass. The pinned library has
    # an unused clock gate with no internal function. No unresolved cell may
    # survive hierarchy, flattening and the Boolean-only BLIF check.
    read = import_designs(src, netlist, lib)
    lower = []
    for name in ("gold", "gate"):
        if name == "gate":
            lower.append("read_liberty -ignore_miss_func " + quoted(lib))
        lower.extend([f"read_json {name}.json", f"hierarchy -check -top {name}", *boolean_model(name)])
    return read, lower


def tools(suite):
    return {f"{d}/{n}": digest(suite / d / n) for d in ("bin", "libexec") for n in ("yosys", "yosys-abc")}


def yosys(out, suite, step, script):
    path = out / (step + ".ys")
    path.write_text("\n".join(script) + "\n")
    result = run_captured([str(suite / "bin/yosys"), "-Q", "-T", "-s", path.name],
                          cwd=out, timeout=180, log_path=out / (step + ".log"))
    require(result.returncode == 0 and "Warning:" not in result.stdout + result.stderr, f"Review Yosys {step} log")


def compare_models(out, suite, lib, read, lower, *, instances_expected=98904):
    for step, script in (("read", read), ("lower", lower)):
        yosys(out, suite, step, script)
        if step == "read":
            build_cuts(out, instances_expected=instances_expected)
    for name in ("gold", "gate"):
        check_blif((out / f"{name}.blif").read_text(), name)
    reset_check(out, suite / "bin/yosys", lib)
    gate = (out / "gate.blif").read_text()
    for control in (None, *CONTROLS):
        name = "gate" if control is None else control
        if control:
            (out / f"{name}.blif").write_text(invert_terminal(gate, control))
        cmd = [str(suite / "bin/yosys-abc"), "-s", "-c", f"cec -T 120 -C 100000 gold.blif {name}.blif"]
        result = run_captured(cmd, cwd=out, timeout=180, log_path=out / (name + ".log"))
        require(result.returncode == 0 and not result.stderr.strip(), f"Review ABC {name} execution")
        verdict(result.stdout, control)


def compare(out, deps, candidate, design=FROZEN):
    out.mkdir(parents=True, exist_ok=False)
    lib = deps / "pdk" / PDK / "libs.ref/sg13cmos5l_stdcell/lib" / LIBERTY
    suite = deps / "tools/oss-cad-suite"
    before = tools(suite)
    pinned = inputs(candidate, design)
    require(digest(lib) == LIB_SHA, "Liberty mismatch")
    check_ff(lib)
    read, lower = commands(candidate, lib)
    compare_models(out, suite, lib, read, lower, instances_expected=INSTANCES[design])
    require(tools(suite) == before and digest(lib) == LIB_SHA and inputs(candidate, design) == pinned,
            "Inputs changed")
    result = dict(schema="pinwheel.release-equivalence.v2", equivalent=True, netlist=view_hashes(design)[TOP + ".v"],
                  rtl=RTL, liberty=LIB_SHA, tools=before, states=BITS, outputs=24, inputs=19,
                  clock_pins=BITS, reset_pins=BITS, rejected_controls=list(CONTROLS),
                  initialization_edge_proved=["gold", "gate"], zero_default_controls_rejected=2,
                  artifacts={f.name: digest(f) for f in sorted(out.iterdir())}, timing_checked=False)
    write(out / "report.json", result)
    return result


def verify(out, design=FROZEN):
    receipt = read_json(out / "report.json")
    require(receipt["schema"] == "pinwheel.release-equivalence.v2" and receipt["equivalent"] is True
            and receipt["rtl"] == RTL and receipt["netlist"] == view_hashes(design)[TOP + ".v"]
            and receipt["liberty"] == LIB_SHA
            and receipt["states"] == receipt["clock_pins"] == receipt["reset_pins"] == BITS
            and receipt["outputs"] == 24 and receipt["inputs"] == 19 and receipt["timing_checked"] is False
            and receipt["initialization_edge_proved"] == ["gold", "gate"]
            and receipt["zero_default_controls_rejected"] == 2
            and receipt["rejected_controls"] == list(CONTROLS), "Incomplete equivalence receipt")
    expected = {f"{k}.{suffix}" for k in ("read", "lower") for suffix in ("log", "ys")}
    expected |= {f"{k}.json" for k in ("rtl", "netlist", "state", "gold", "gate")}
    expected |= {"gold.blif", *(f"{k}.{s}" for k in ("gate", *CONTROLS) for s in ("log", "blif"))}
    expected |= {f"reset-{k}.{s}" for k in ("gate", "gold") for s in ("sv", "ys", "log")}
    require(receipt["artifacts"].keys() == expected, "Incomplete equivalence artifacts")
    for name, sha in receipt["artifacts"].items():
        file_record(out, name, sha)
    verdict((out / "gate.log").read_text())
    for name in ("gold", "gate"):
        reset_verdict((out / ("reset-" + name + ".log")).read_text())
    for control in CONTROLS:
        verdict((out / (control + ".log")).read_text(), control)
    return dict(report_sha256=digest(out / "report.json"), states=BITS, outputs=24, initialization_proofs=2,
                rejected_controls=len(CONTROLS) + 2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("candidate", "deps", "out"):
        parser.add_argument("--" + key, required=True, type=Path)
    add_design(parser)
    args = parser.parse_args()
    out = args.out.resolve()
    require(out.is_relative_to(ROOT / "build"), "Use a fresh build directory")
    compare(out, args.deps.resolve(strict=True), args.candidate.resolve(strict=True), args.design)
    print(verify(out, args.design))
