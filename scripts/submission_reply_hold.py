"""Diagnose two classes of short reply paths without disabling any timing checks.

The proof is about controlling values at the pins of specific ideal cells.
It assumes stable external enables, settled combinational logic and one
clean transition per changing register. It grants no timing exceptions.
"""
import argparse
from collections import Counter
from pathlib import Path
import re

import submission_equivalence as eq
from submission_extract import STA, STOCK
from submission_precheck import CURRENT, PDK, ROOT, TOP, release
from submission_timing import endpoints, hold_paths
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write

FRONT = "engine.frontend."
FAMILIES = {("r_reply_logical", "r_last_reply"): "r_crc_count",
            ("r_last_reply", "r_response"): "r_active"}
CONTROLS = ["raw_first", "raw_second", "no_reply", "no_cache"]
FUNCTIONS = dict(buf_1="A", nand2_1="!(A*B)", and2_1="(A*B)", nand3_1="!(A*B*C)",
                 nor3_1="!(A+B+C)", mux2_1="(!S*A0)+(S*A1)", nor2b_1="!(A+!B_N)")


def paths(timing):
    report = read_json(timing / "readback.json")
    rows = report["scenarios"]["stock"]["cases"]
    require(report["schema"] == "pinwheel.current-ttihp27a-timing.v1" and report["qualified_timing"] is False
            and report["target_gds_sha256"] == release.GDS and report["sta_sha256"] == STA
            and report["image"] == STOCK.image and report["pdk"] == CURRENT.pdk
            and len(rows) == len({row["corner"] for row in rows}) == 9, "Use all current timing corners")
    bad = {}
    for row in rows:
        name = "stock-" + row["corner"] + ".log"
        file_record(timing / "results", name, row["log_sha256"])
        text = (timing / "results" / name).read_text()
        values = endpoints(text, "min")
        hold = row["hold"]
        stats = hold_paths(text, hold["endpoint"])
        require(stats["register_to_register"] == hold["violations"] == sum(v < 0 for v in values.values()),
                "Revisit non-register violations")
        for end, start in re.findall(r"^PINWHEEL_HOLD_START\t(\S+)\t(\S+)$", text, re.M):
            if values[end] < 0:
                pair = (start[:-2], end[:-2])
                bad[pair] = min(bad.get(pair, 0), values[end])
    require(len(bad) == 4298 and len({b for _, b in bad}) == 4293, "Review changed min paths")
    return dict(sorted(bad.items(), key=lambda p: p[1]))


def check_functions(lib):
    cells = {name: body for name, body in re.findall(r"^  cell \(sg13cmos5l_(\w+)\) \{(.*?)^  \}", lib, re.M | re.S)}
    for name, expr in FUNCTIONS.items():
        require(re.findall(r'^\s*function\s*:\s*"([^"]+)"\s*;', cells[name], re.M) == [expr],
                f"Review Liberty function for {name}")


def connections(module, state, bad):
    """Trace back each direct mux input, reset clamp and controlling pin through actual buffers."""
    by_name = {row["instance"]: row for row in state}
    by_bit = {tuple(row["alias"]): row["gate_q"] for row in state}
    drivers = {}
    for cell in module["cells"].values():
        for pin, bits in cell["connections"].items():
            if cell["port_directions"][pin] == "output" and bits:
                require(len(bits) == 1 and bits[0] not in drivers, "Ambiguous gate output")
                drivers[bits[0]] = cell

    def unbuffer(bit):
        seen = set()
        while bit in drivers and drivers[bit]["type"] == "sg13cmos5l_buf_1":
            require(bit not in seen, "Buffer cycle")
            seen.add(bit)
            bit = drivers[bit]["connections"]["A"][0]
        return bit

    def pins(bit, name):
        cell = drivers[unbuffer(bit)]
        require(cell["type"] == "sg13cmos5l_" + name, "Unexpected cell on control path")
        return {p: w[0] for p, w in cell["connections"].items()}

    found = []
    for (start, end), slack in bad.items():
        source, target = by_name[start], by_name[end]
        family = tuple(row["alias"][0].removeprefix(FRONT) for row in (source, target))
        if family not in FAMILIES:
            continue
        reg = FAMILIES[family]
        d = module["cells"][end]["connections"]["D"][0]
        clamp = pins(d, "nor2b_1")
        reset = pins(clamp["A"], "nand2_1")
        require({unbuffer(reset[k]) for k in "AB"} == {module["ports"][p]["bits"][0] for p in ("ena", "rst_n")},
                "Reset clamp changed")
        mux = pins(clamp["B_N"], "mux2_1")
        require(mux["A1"] == source["gate_q"], "Launch pin no longer directly feeds mux A1")
        # A stable zero blocks selection, independent of every other input.
        # For the CRC branch NAND3 drives 1, NOR3 drives 0, then both ANDs drive 0.
        bit = pins(mux["S"], "and2_1")["A"]
        if reg == "r_crc_count":
            bit = pins(bit, "and2_1")["B"]
            bit = pins(bit, "nor3_1")["B"]
            bit = pins(bit, "nand3_1")["B"]
        else:
            bit = pins(pins(bit, "and2_1")["A"], "and2_1")["A"]
        require(unbuffer(bit) == by_bit[FRONT + reg, 0], "Unexpected controlling register")
        found.append(dict(start=start, end=end, slack_ns=slack, blocker=reg,
                          launch=source["alias"], capture=target["alias"]))
    return found


def wrapper(state):
    def first(label, width):
        positions = {row["alias"][1]: row["index"] for row in state if row["alias"][0] == FRONT + label}
        start = positions[0]
        require(positions == {i: start + i for i in range(width)}, "Check register order for " + label)
        return start

    phase, active, crc = first("r_phase", 3), first("r_active", 1), first("r_crc_count", 6)
    reply, last = first("r_reply_logical", 192), first("r_last_reply", 208)
    return f"""module guards(input clk, ena, rst_n, input [7:0] ui_in, uio_in,
               input [6038:0] present, output valid, raw_first, raw_second, no_reply, no_cache);
  wire [6038:0] next, clockpins, resetpins;
  wire [7:0] uo_out, uio_out, uio_oe;
  gate dut(.*);
  function automatic invariant(input [6038:0] q);
    invariant = (q[{phase}+:3] == 0 || !q[{active}]) &&
                (q[{phase}+:3] == 4 || !q[{crc}]);
  endfunction
  wire run = rst_n && ena;
  wire reply = next[{reply}+:192] != present[{reply}+:192];
  wire cache = next[{last}+:208] != present[{last}+:208];
  assign raw_first  = !run || !reply || (!present[{crc}] && !next[{crc}]);
  assign raw_second = !run || !cache || (!present[{active}] && !next[{active}]);
  assign valid = (run || invariant(next)) &&
                 (!invariant(present) || (invariant(next) && raw_first && raw_second));
  assign no_reply = !(invariant(present) && run && next[{reply+91}] != present[{reply+91}]);
  assign no_cache = !(invariant(present) && run && next[{last+176}] != present[{last+176}]);
endmodule
"""


def analysis(proof, timing):
    state = read_json(proof / "state.json")["pairs"]
    gates = read_json(proof / "netlist.json")["modules"][TOP]
    bad = paths(timing)
    found = connections(gates, state, bad)
    require(Counter(r["blocker"] for r in found) == {"r_crc_count": 51, "r_active": 193}
            and [(r["start"], r["end"]) for r in found[:3]] == list(bad)[:3], "Reply path coverage changed")
    return state, bad, found


def verdict(log):
    verdicts = re.findall(r"^SAT proof finished - (.*)$", log, re.M)
    require(verdicts == ["no model found: SUCCESS!"] + ["model found: FAIL!"] * len(CONTROLS),
            "Missing proof or control witness")


def verify(proof, timing, out):
    record = read_json(out / "report.json")
    require(record["schema"] == "pinwheel.reply-hold.v1" and record["timing_qualified"] is False
            and record["timing_exceptions"] == [] and record["controls"] == CONTROLS
            and record["reference"] == digest(proof / "report.json")
            and record["timing_sha256"] == digest(timing / "readback.json")
            and record["receipts"].keys() == {"guard.log", "guard.ys", "guards.sv"}, "Wrong guard evidence")
    for name, sha in record["receipts"].items():
        file_record(out, name, sha)
    verdict((out / "guard.log").read_text())
    state, bad, found = analysis(proof, timing)
    require((out / "guards.sv").read_text() == wrapper(state)
            and record["pairs"] == found and record["negative_pairs"] == len(bad), "Changed guard coverage")
    return dict(report_sha256=digest(out / "report.json"), observed_pairs=len(bad), guarded_pairs=len(found))


def prove(proof, timing, deps, out):
    reference = eq.verify(proof)
    suite = deps / "tools/oss-cad-suite"
    lib = deps / "pdk" / PDK / "libs.ref/sg13cmos5l_stdcell/lib" / eq.LIBERTY
    file_record(lib.parent, lib.name, eq.LIB_SHA)
    check_functions(lib.read_text())
    state, bad, found = analysis(proof, timing)
    require(out.is_relative_to(ROOT / "build"), "Keep diagnostics under build/")
    out.mkdir(parents=True)
    (out / "guards.sv").write_text(wrapper(state))
    # Removing the inductive invariant must break each implication. The two
    # additional controls check that representative bits can change in the model.
    script = ["read_liberty -ignore_miss_func " + eq.quoted(lib), "read_json " + eq.quoted(proof / "gate.json"),
              "read_verilog -sv guards.sv", "hierarchy -check -top guards", "proc", "flatten", "check -assert",
              "opt", "check -assert", "sat -timeout 120 -verify -prove valid 1"]
    script.extend("sat -timeout 120 -falsify -prove " + p + " 1 -show ena,rst_n" for p in CONTROLS)
    eq.yosys(out, suite, "guard", script)
    verdict((out / "guard.log").read_text())
    require(eq.verify(proof) == reference and paths(timing) == bad, "Inputs changed")
    write(out / "report.json", dict(schema="pinwheel.reply-hold.v1", reference=reference["report_sha256"],
          timing_sha256=digest(timing / "readback.json"), tools=eq.tools(suite), controls=CONTROLS,
          receipts={p.name: digest(p) for p in out.iterdir()}, negative_pairs=len(bad),
          pairs=found, timing_exceptions=[], timing_qualified=False))
    print(len(found), "direct mux paths checked,", len(bad), "negative pairs retained")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("proof", "timing", "deps", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    prove(args.proof.resolve(strict=True), args.timing.resolve(strict=True),
          args.deps.resolve(strict=True), args.out.resolve())
