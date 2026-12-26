"""Check the smaller, independently synthesized 3.1.0 stock netlist after initialization.

Two ABC combinational proofs cover a base case from unrelated binary states
and a step case from any related state. This is specific to the pinned
synthesis. It never approves a replacement layout.
"""
import argparse
import json
from pathlib import Path
import re

from process_group import run_captured
from streaming_mapped_flow import quoted
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import submission_equivalence as eq
from submission_stock import STOCK

NETLIST = "65ac1d746b98d5232edb7b00bb4f89ab9d3eb77b82e48defc0dad4f8a7309dc3"
FRONT = "engine.frontend."
CORE = "engine.core."
# These five equalities in frontend.sv test the three-bit phase against 0..4.
PHASE = tuple(FRONT + "_GEN_" + n for n in ("1", "187", "666", "684", "685"))
PINS = dict(eq.IN, x=6039, y=5799), dict(eq.OUT, projected=5799, spec_ok=1, impl_ok=1)


def bit_label(label):
    """The stock writer scalarizes vectors using escaped names ending in [i]."""
    name, i = label
    match = re.fullmatch(r"(.+)\[(\d+)\]", name)
    return (match[1], int(match[2])) if match and i == 0 else label


def correspondence(src, dst):
    basis = {label: q for q, labels in src.items() for label in labels}
    phases = [basis[FRONT + "r_phase", i] for i in range(3)]
    # Seven register Qs were retained under internal combinational aliases.
    # Their correspondence is a conjecture tested by both proofs below.
    renamed = {(CORE + "_GEN_1028", 0): (FRONT + "r_request", 143)}
    renamed.update({(FRONT + "_GEN_" + str(op), b): (FRONT + "r_request_crc", b - 4)
                    for op, bits in [(100, [5, 12]), (102, [4, 9, 10, 11])] for b in bits})
    shared, onehot, extra = {}, {}, set()
    for bit, labels in dst.items():
        labels = list(map(bit_label, labels))
        mapped = {basis[label] for label in labels if label in basis}
        if not mapped and len(labels) == 1:
            name, index = labels[0]
            if index == 0 and name in PHASE:
                onehot[PHASE.index(name)] = bit
                continue
            require(labels[0] in renamed, "New stock register name")
            extra.add(labels[0])
            mapped.add(basis[renamed[labels[0]]])
        require(len(mapped) == 1, "Ambiguous alias")
        q = mapped.pop()
        require(q not in shared, "Two stock bits would share one RTL bit")
        shared[q] = bit
    require(extra == renamed.keys() and onehot.keys() == set(range(5)) and len(shared) == 5794,
            "Wrong stock pairing")

    # The next 33 bits may vary freely. We prove their values cannot affect
    # the projection or public outputs. The following 197 must stay zero.
    free = [basis[CORE + "r_current_word", 63]]
    free += [basis[CORE + n, i] for n in ("r_rx_produced", "r_tx_consumed") for i in range(16)]
    zeros = [basis[CORE + "r_tx_shift", 0], basis[FRONT + "r_export_bits", 6], basis[FRONT + "r_code", 3]]
    zeros += [basis[FRONT + "r_export_data", i] for i in range(32, 64)]
    zeros += [basis[FRONT + "r_crc_work", i] for i in range(9)]
    copies = []
    for field, offset in (("r_reply_logical", 0), ("r_last_reply", 16), ("r_response", 16)):
        # Reserved reply fields, zero padding and the four repeated set
        # bits of the reply tag. In the two framed replies the CRC is first.
        zeros.extend(basis[FRONT + field, b + offset] for b in
                     [*range(9), 16, 31, *range(128, 160), 179, 180, 182, 183, 184, 186, 189, 191])
        copies.extend((basis[FRONT + field, b + offset], basis[FRONT + field, 181 + offset])
                      for b in (185, 187, 188, 190))
    order = sorted(shared)
    source = order + phases + free + zeros + [q for q, _ in copies]
    target = [shared[q] for q in order] + [onehot[v] for v in range(5)]
    require((len(free), len(zeros), len(copies)) == (33, 197, 12)
            and len(source) == len(set(source)) == 6039 and set(source) == src.keys()
            and len(target) == len(set(target)) == 5799 and set(target) == dst.keys(), "Incomplete state coverage")
    return dict(source=source, target=target, copies=[order.index(q) for _, q in copies],
                shift_one=order.index(basis[CORE + "r_tx_shift", 1]))


def wrapper(name, copies, case):
    """Parameterize every valid pair without placing assumptions in the solver."""
    require(len(copies) == 12 and all(0 <= i < 5794 for i in copies), "Bad copy positions")
    require(name in ("spec", "impl") and case in ("init", "step", "control"), "Wrong proof role")
    rtl = name == "spec"
    width = 6039 if rtl else 5799

    def tags(wire):
        return "{" + ", ".join(f"{wire}[{i}]" for i in reversed(copies)) + "}"

    # Source order is 5794 shared, three phase, 33 free, 197 zero, 12 copies.
    # The control frees the low bit of r_tx_shift, which can feed bit one.
    zero = "196'b0, x[5830]" if case == "control" else "197'b0"
    constrained = "{" + tags("x") + ", " + zero + ", x[5829:5797], phase, x[5793:0]}"
    active = constrained if rtl else "{5'b1 << phase, x[5793:0]}"
    # The negative experiment drops the same invariant at both ends. That
    # rules out a trivial counterexample from simply retaining a bad bit.
    first_zero = 5831 if case == "control" else 5830
    invariant = f"nxt[5796:5794] <= 3'd4 && nxt[6026:{first_zero}] == 0 && nxt[6038:6027] == " + tags("nxt")
    return f"""module {name}(input [6038:0] x, input [5798:0] y, input clk, ena, rst_n, input [7:0] ui_in, uio_in,
    output [7:0] uo_out, uio_oe, uio_out, output [5798:0] projected, output spec_ok, impl_ok);
    wire [2:0] phase = (x[5796:5794] <= 3'd4) ? x[5796:5794] : 3'd0;
    wire [{width-1}:0] state = {('x' if rtl else 'y') if case == 'init' else active};
    wire [{width-1}:0] nxt, clocks, resets;
    {'gold' if rtl else 'gate'} dut(.present(state), .next(nxt), .clockpins(clocks), .resetpins(resets),
        .clk(clk), .ena(ena), .rst_n({'rst_n && !ena' if case == 'init' else 'rst_n'}), .ui_in(ui_in), .uio_in(uio_in),
        .uo_out(uo_out), .uio_out(uio_out), .uio_oe(uio_oe));
    wire clocking_ok = (clocks == {{{width}{{clk}}}}) && (&resets);
    assign projected = {"{5'b1 << nxt[5796:5794], nxt[5793:0]}" if rtl else "nxt"};
    assign spec_ok = {"clocking_ok && " + invariant if rtl else "1'b1"};
    assign impl_ok = {"1'b1" if rtl else "clocking_ok"};
endmodule
"""


def pair_models(out):
    modules = [read_json(out / (k + ".json"))["modules"][eq.TOP] for k in ("rtl", "netlist")]
    source, src = eq.cut(modules[0], False)
    target, dst = eq.cut(modules[1], True, width_expected=5799, instances_expected=42493)
    mapping = correspondence(src, dst)
    write(out / "mapping.json", mapping)
    for i, (name, state, order) in enumerate((("gold", source, "source"), ("gate", target, "target"))):
        eq.expose(modules[i], state, mapping[order])
        with (out / (name + ".json")).open("x") as f:
            json.dump(dict(modules={name: modules[i]}), f)
    return mapping


def test_case(out, suite, lib, mapping, case):
    directory = out / case
    directory.mkdir()
    script = []
    for side, model in (("spec", "gold"), ("impl", "gate")):
        if model == "gate":
            script.append("read_liberty -ignore_miss_func " + quoted(lib))
        (directory / (side + ".sv")).write_text(wrapper(side, mapping["copies"], case))
        script.extend([f"read_json ../{model}.json", f"read_verilog -sv {side}.sv",
                       f"hierarchy -check -top {side}", "proc", *eq.boolean_model(side)])
    eq.yosys(directory, suite, "lower", script)
    for side in ("spec", "impl"):
        eq.check_blif((directory / (side + ".blif")).read_text(), side, pin_widths=PINS)
    cmd = [str(suite / "bin/yosys-abc"), "-s", "-c", "cec -T 240 -C 100000 spec.blif impl.blif"]
    result = run_captured(cmd, cwd=directory, timeout=300, log_path=directory / "abc.log")
    require(result.returncode == 0 and not result.stderr.strip(), "Review projection comparison")
    if case == "control":
        expected = "projected[" + str(mapping["shift_one"]) + "]"
        mismatch = re.findall(r"^Verification failed for at least 1 outputs: +(\S+)$", result.stdout, re.M)
        require("Networks are NOT EQUIVALENT" in result.stdout and mismatch == [expected]
                and "x[5830]=1" in result.stdout and "Warning:" not in result.stdout,
                "Expected a counterexample when the low shift bit is unconstrained")
    else:
        eq.verdict(result.stdout)


def check_build(build):
    record = read_json(build / "execution.json")
    require(record["mode"] == "synthesis-only" and record["status"] == "pass" and record["exit_code"] == 0
            and record["stage_sha256"] == digest(build / "stage.json") and record["image"] == STOCK.image
            and record["inputs_unchanged"] and record["cleanup"]["status"] == "absent", "Wrong stock build")
    src = build / "project/src"
    for name, sha in eq.RTL.items():
        file_record(src, name, sha)
    nl = build / "project/runs/wokwi/06-yosys-synthesis"
    path = eq.TOP + ".nl.v"
    file_record(nl, path, NETLIST)
    return src, nl / path


def prove(out, build, deps):
    src, netlist = check_build(build)
    suite = deps / "tools/oss-cad-suite"
    lib = deps / "pdk" / eq.PDK / "libs.ref/sg13cmos5l_stdcell/lib" / eq.LIBERTY
    before = eq.tools(suite)
    execution = digest(build / "execution.json")
    require(digest(lib) == eq.LIB_SHA, "Liberty mismatch")
    eq.check_ff(lib)
    out.mkdir(parents=True, exist_ok=False)
    eq.yosys(out, suite, "read", eq.import_designs(src, netlist, lib))
    mapping = pair_models(out)
    for case in ("init", "step", "control"):
        test_case(out, suite, lib, mapping, case)
    require(eq.tools(suite) == before and digest(lib) == eq.LIB_SHA and check_build(build) == (src, netlist)
            and digest(build / "execution.json") == execution, "Inputs changed during proof")
    report = dict(schema="pinwheel.stock-projection.v1", rtl=eq.RTL, netlist=NETLIST, stock_execution=execution,
                  liberty=eq.LIB_SHA, tools=before, shared=5794, phase=[3, 5], free=33, zero=197, copies=12,
                  independent_initialization=True, related_step=True, low_bit_counterexample=True,
                  outputs=24, inputs=19, routed=False, timing_checked=False,
                  artifacts={str(p.relative_to(out)): digest(p) for p in sorted(out.rglob("*")) if p.is_file()})
    write(out / "report.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("deps", "build", "out"):
        parser.add_argument("--" + option, type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    require(out.is_relative_to(eq.ROOT / "build"), "Keep the proof in a fresh local build directory")
    prove(out, args.build.resolve(strict=True), args.deps.resolve(strict=True))
    print(digest(out / "report.json"), out / "report.json")
