"""Drive the fixed 27a selection through the published controller and row-mux netlists."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from zipfile import ZipFile

from process_group import run_captured
from streaming_8x4_jane_street_behavior import DEPTH, PDK_MODELS, bridge_source, succession
from streaming_8x4_tt_clean_harden import git_archive
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_ready_hx711 import demonstrate
from streaming_tt_signoff import write
from submission_parent import CONFIG, PDK, ROOT, SOURCES, TOP, TRACE
from submission_parent_power import ARCHIVES
from submission_precheck import FROZEN, add_design, view_hashes

FIXED = "d8dfd6424239fd43632de9d706402b1feeeaeea1dfb3e7afb30b2b3bb4769fa9"
WRAPPER = "259e439dbfa854d86f55f8dd230d80f491c38aad8f0e4b10d1a0f1196cf29b16"
MODELS = "6c0074865740af63ff115f5f2853d5952dbc495bad2a87f22e286d969f38074f"
LIB = "sg13cmos5l_stdcell.v"


def tristate_model(text):
    # Match the public shuttle's verilog/dv/mux/Makefile. A primitive buf
    # maps a high-impedance Z to X. The six gated buffers must preserve Z.
    fixed, n = re.subn(r"(?m)^([ \t]*)buf \(Z, raw_Z\);", r"\1assign Z = raw_Z;", text)
    require(n == 6, "Unexpected set of tri-state buffers")
    return fixed


def bridge():
    base = bridge_source(DEPTH)
    require(base.count(TOP + " dut(") == base.count("    fd=$fopen") == 1, "Unexpected public bridge")
    base = base.replace(TOP + " dut(", "pinwheel_shuttle dut(")
    base = base.replace("    fd=$fopen", "    wait(dut.selected);\n    fd=$fopen")
    return base + """
module pinwheel_shuttle(input [7:0] ui_in, uio_in, input ena, clk, rst_n,
                         output [7:0] uio_out, uio_oe, uo_out);
  wire [47:0] out, oe;
  tri [47:0] analog;
  reg run=0, sel_reset=1, sel_inc=0, selected=0;
  wire [47:0] inp={24'b0, uio_in, ui_in, rst_n, clk, 3'b0, sel_reset, sel_inc, run};
  tt_top top(.io_in(inp),.io_out(out),.io_oex(oe),.io_ana(analog),.k_zero(),.k_one());
  assign uio_out=out[23:16];
  assign uio_oe=oe[23:16];
  assign uo_out=out[31:24];

  // Only the selection test observes internal enables. The four protocols
  // and the sensor still use the public digital bus exclusively.
  wire picked=top.branch[1].check_mask.l_um_ena[17];
  wire switched=top.branch[1].check_mask.l_um_pg_ena[17];
  integer i;
  initial begin
    #20; sel_reset=0; #40; sel_reset=1; #40;
    for(i=0;i<1024;i=i+1) begin
      if(picked!==0 || switched!==0) $fatal(1,"Active when disabled at %d",i);
      run=1;#20;
      if(picked!==(i==49) || switched!==(i==49))
        $fatal(1,"Alias at %d: enable=%b switch=%b",i,picked,switched);
      if(i==47 && (uio_oe!==0 || uo_out!==0)) $fatal(1,"Empty slot contaminated");
      if(i==48 && (uio_oe!==8'hxx || uo_out!==8'hxx)) $fatal(1,"Missing unknown control");
      run=0;#10;sel_inc=1;#10;sel_inc=0;#10;
    end
    sel_reset=0;#40;sel_reset=1;#40;
    repeat(49) begin sel_inc=1;#10;sel_inc=0;#10;end
    run=1;#40;
    if(picked!==1 || switched!==1 || oe[31:24]!==8'hff) $fatal(1,"Wrong selected address");
    selected=1;
  end
endmodule
"""


def prepare(snapshot, archive, fixed, out):
    mux = out / "multiplexer"
    git_archive(snapshot / "multiplexer", SOURCES["multiplexer"][1], mux, ("py", "cfg", "rtl"))
    shutil.copyfile(mux / "rtl/tt_top.v", out / "tt_top.v")
    env = dict(os.environ, TT_CONFIG=CONFIG)
    env.pop("TT_MODULES", None)
    env.pop("PYTHONPATH", None)
    for name, gen, args in (("tt_defs.vh", "gen_tt_defs", []), ("tt_user_module.v", "gen_tt_user_module", [fixed])):
        with (out / name).open("x") as f:
            subprocess.run([sys.executable, "-B", f"py/{gen}.py", f"rtl/{name}.mak", *args],
                           cwd=mux, env=env, stdout=f, check=True, timeout=30)
    file_record(out, "tt_user_module.v", WRAPPER)
    text = (out / "tt_user_module.v").read_text()
    others = set(re.findall(r"^\s+(tt_um_\w+)\s+tt_um_I\s+\(", text, re.M)) - {TOP}
    switches = set(re.findall(r"^\s+(tt_(?:pg|asw)_\w+)\s+\w+\s+\(", text, re.M))
    require(len(others) == 51, "Wrong number of other designs")
    file_record(archive.parent, archive.name, ARCHIVES["macros"][1])
    with ZipFile(archive) as z, (out / "others.v").open("x") as f:
        for name in ("tt_ctrl.nl.v", "tt_mux.nl.v"):
            (out / name).write_bytes(z.read("ol2/tt_top/verilog/" + name))
        for name in sorted(switches):
            f.write(z.read(f"ol2/tt_top/verilog/{name}.v").decode() + "\n")
        # Make leakage from a deselected neighbour observable on the bus.
        for name in sorted(others):
            f.write(f"""module {name}(input [7:0] ui_in,uio_in,input clk,rst_n,ena,inout [7:0] ua,
                     output [7:0] uio_out,uio_oe,uo_out);
    assign {{uio_oe,uio_out,uo_out}}=24'bx;
  endmodule
""")
    (out / "bridge.sv").write_text(bridge())


def parent_views(check, design):
    parent = read_json(check / "report.json")
    pins = view_hashes(design)
    if design == FROZEN and parent["schema"] == "pinwheel.local-parent.v1":
        require("design" not in parent and "pins" not in parent, "Mixed parent version")
    else:
        require(parent["schema"] == "pinwheel.local-parent.v2" and parent["design"] == design
                and parent["pins"] == pins, "Different parent candidate")
    for path, sha in pins.items():
        file_record(check / "preview/tt_submission", path, sha)
    return parent


def run(resources, snapshot, archive, check, out, design=FROZEN):
    require(out.is_relative_to(ROOT / "build") and not out.exists(), "Use a fresh directory under build/")
    parent = parent_views(check, design)
    out.mkdir(parents=True)
    file_record(check, "fixed.yaml", FIXED)
    prepare(snapshot, archive, check / "fixed.yaml", out)
    models = resources / f"pdk/{PDK}/libs.ref/sg13cmos5l_stdcell/verilog"
    for name, sha in PDK_MODELS.items():
        file_record(models, name, sha)
    (out / LIB).write_text(tristate_model((models / LIB).read_text()))
    file_record(out, LIB, MODELS)
    gates = check / f"preview/tt_submission/{TOP}.v"
    require(not re.search(r"sg13cmos5l_(?:ebufn|einvn)_", gates.read_text()),
            "The tri-state workaround would affect a Pinwheel cell")
    tools = resources / "tools/oss-cad-suite/bin"
    sources = [gates, models / "sg13cmos5l_udp.v", *(out / p for p in (
        "tt_ctrl.nl.v", "tt_mux.nl.v", "others.v", "tt_user_module.v", "tt_top.v", "bridge.sv"))]
    for label, model in (("original", models / LIB), ("selector", out / LIB)):
        exe = out / (label + ".vvp")
        # FORMAL omits the logos in tt_top. Leave SIM undefined to bind
        # the gate versions without RTL parameter overrides.
        command = [tools / "iverilog", "-g2012", "-DGL_TEST", "-DFUNCTIONAL", "-DFORMAL",
                   "-s", "streaming_quad_host_bridge", "-o", exe, model, *sources]
        result = run_captured(command, cwd=out, timeout=180, log_path=out / (label + "-compile.log"))
        require(result.returncode == 0, "Selector compilation failed")
        probe = subprocess.run([tools / "vvp", exe], cwd=out, input="", capture_output=True, text=True, timeout=90)
        (out / (label + "-select.log")).write_text(probe.stdout + probe.stderr)
        if label == "original":
            require(probe.returncode != 0 and "Empty slot contaminated" in probe.stdout,
                    "Unmodified tri-state control did not detect the expected error")
        else:
            require(probe.returncode == 0 and "$finish called" in probe.stdout and not probe.stderr,
                    "Address selection failed")
    trace = succession(tools / "vvp", exe, out / "selector.bin")
    require(trace["trace"]["sha256"] == TRACE and trace["trace"]["edges"] == 22323
            and trace["exit_code"] == 0, "Selector changed the public trace")
    print("All 1024 selector codes checked. Four programs matched.", flush=True)
    sensor = demonstrate(tools / "vvp", exe)
    direct = parent["wrapper"]["result"]
    require(trace == direct, "Selector and direct wrapper differ")
    write(out / "report.json", dict(schema="pinwheel.selector.v2", address=49, codes=1024, others_unknown=51,
                                    design=design, pins=view_hashes(design), parent=digest(check / "report.json"),
                                    original_rejected=True, tri_state_model=MODELS, original_models=PDK_MODELS,
                                    files={f.name: digest(f) for f in [*sources, out / "tt_defs.vh"]},
                                    result=trace, sensor=sensor, allocated=False, board_exercised=False))
    print("Sensor reads passed through the selected gates.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("resources", "snapshot", "archive", "check", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    add_design(parser)
    args = parser.parse_args()
    run(args.resources.resolve(), args.snapshot.resolve(), args.archive.resolve(), args.check.resolve(),
        args.out.resolve(), args.design)
