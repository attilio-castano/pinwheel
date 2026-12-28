"""Test an offline copy of the December 27a project list, including the generated user wrapper."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from streaming_8x4_jane_street_behavior import DEPTH, PDK_MODELS, bridge_source, compile_model, succession
from streaming_8x4_tt_clean_harden import git_archive
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from submission_package import ARTIFACT, PDK, ROOT, TOP, unpack
from submission_precheck import FROZEN, add_design, view_hashes

SOURCES = {
    "shuttle": ("tinytapeout-ihp-27a", "3c66f7c4593b62ca7990b1f4016b801352a6e5d4"),
    "multiplexer": ("tt-multiplexer", "7c96bba11fcc9f0926e276c397cb2293961ed35d"),
    "support": ("tt-support-tools", "a329b99ef7e38e8c7953c06e2a02fb94bf67dbdd"),
}
CONFIG = "ihp-sg13cmos5l-36.yaml"
NAME = TOP.removeprefix("tt_um_")
SWITCH = "tt_pg_1v5_hp_4"
LOCAL = "https://example.invalid/local/pinwheel"
TRACE = "a4cacb076ff79221228d60c5ccda0a867a902944a64121c33a3a1c036ecd151c"


def compare_indexes(control, candidate):
    def unique(rows):
        macros = {row["macro"]: row for row in rows}
        require(len(macros) == len(rows), "Repeated macro in shuttle index")
        return macros

    a, b = unique(control), unique(candidate)
    require(TOP not in a and b.keys() == a.keys() | {TOP}, "Changed existing project list")
    require(b[TOP]["repo"] == LOCAL and b[TOP]["commit"] == "0" * 40
            and b[TOP]["tiles"] == "8x4", "Not the local 8x4 fixture")
    moved = []
    for name, old in a.items():
        new = b[name]
        for field in ("tiles", "commit", "repo"):
            require(old[field] == new[field], f"Existing project changed: {name}")
        if old != new:
            moved.append(name)
    return dict(original=len(a), placed=len(b), added=b[TOP], moved=sorted(moved))


def check_slots(original, placed):
    indexed = {m["name"]: m for m in placed}
    require(len({m["name"] for m in original}) == len(original) and all(m["name"] != NAME for m in original)
            and len(indexed) == len(placed) == len(original) + 1 and NAME in indexed
            and all(indexed.get(m["name"]) == m for m in original), "Moved a fixed macro")
    return indexed[NAME]


def roundtrip(preview, out, design=FROZEN):
    """Use the precheck environment, since the shuttle renderer requires an older KLayout."""
    import importlib.metadata
    import klayout.db as db
    from submission_package import OAS, PREVIEW, artifact, layouts_equal

    require(importlib.metadata.version("klayout") == "0.30.8", "Wrong precheck reader")
    receipt = artifact(preview, PREVIEW, design)
    converted = out / (TOP + ".gds")
    layout = db.Layout()
    layout.read(str(preview / OAS))
    layout.write(str(converted))
    original = preview / "tt_submission" / converted.name
    comparison = layouts_equal(original, converted)
    require(comparison == receipt["geometry"], "OASIS readback differs from preview")
    write(out / "geometry.json", dict(preview=receipt, converted=digest(converted), comparison=comparison))


def insert(preview, projects):
    dest = projects / TOP
    order = max(read_json(p)["sort_id"] for p in projects.glob("*/commit_id.json")) + 1
    dest.mkdir()
    shutil.copytree(preview / "docs", dest / "docs")
    for name in ("LICENSE", "info.yaml"):
        shutil.copyfile(preview / name, dest / name)
    for name in ("pdk.json", TOP + ".v", TOP + ".lef", TOP + ".oas"):
        shutil.copyfile(preview / "tt_submission" / name, dest / name)
    identity = read_json(preview / "tt_submission/commit_id.json")
    identity.update(repo=LOCAL, commit="0" * 40, sort_id=order, analog=False, project_id="pinwheel-local")
    write(dest / "commit_id.json", identity)


def configure(snapshot, work, out, preview=None):
    work.mkdir()
    repo = snapshot / "shuttle"

    def git(*args):
        return subprocess.check_output(["git", *args], cwd=work, text=True, timeout=90).strip()

    git("init", "-q")
    git("fetch", "--no-tags", "--depth=1", str(repo), SOURCES["shuttle"][1])
    git("checkout", "--quiet", "--detach", SOURCES["shuttle"][1])
    git("remote", "add", "origin", "https://example.invalid/local/ttihp27a")
    for name, path in (("multiplexer", "tt-multiplexer"), ("support", "tt")):
        commit = SOURCES[name][1]
        require(git("rev-parse", "HEAD:" + path) == commit, "Shuttle submodule changed")
        git_archive(snapshot / name, commit, work / path)
    if preview:
        insert(preview, work / "projects")
    with (out / (work.name + ".log")).open("x") as log:
        subprocess.run([sys.executable, "-B", "tt/configure.py", "--update-shuttle"], check=True, cwd=work,
                       stdout=log, stderr=subprocess.STDOUT, timeout=600)
    index = work / "shuttle_index.json"
    shutil.copyfile(index, out / (work.name + ".json"))
    return read_json(index)["projects"]


def fixture(mux, block):
    source = bridge_source(DEPTH)
    # Retain the pad model and host timing. Drive the packed input bus on the
    # selected user wrapper instead of connecting directly to the leaf.
    require(source.count(TOP + " dut(") == 1, "Unexpected public bridge")
    adapter = f"""
module pinwheel_selected(input [7:0] ui_in, uio_in, input ena, clk, rst_n,
                         output [7:0] uio_out, uio_oe, uo_out);
  tt_user_module #(.MUX_ID({mux}), .BLK_ID({block})) selected(
    .iw({{uio_in,ui_in,rst_n,clk}}), .ow({{uio_oe,uio_out,uo_out}}),
    .ena(ena), .pg_ena(1'b1), .k_zero(1'b0), .ana());
endmodule
"""
    return source.replace(TOP + " dut(", "pinwheel_selected dut(") + adapter


def check_ports(module):
    """Inspect elaborated nets even for pins that never change in the demo."""
    ports = {name: port["bits"] for name, port in module["ports"].items()}
    iw, ow, ena, pg = (ports[k] for k in ("iw", "ow", "ena", "pg_ena"))
    nets = iw + ow + ena + pg
    require([len(bus) for bus in (iw, ow, ena, pg)] == [18, 24, 1, 1]
            and len(set(nets)) == 44 and all(type(n) is int for n in nets),
            "Malformed packed interface")
    cells = {c["type"]: c["connections"] for c in module["cells"].values()}
    expected = dict(clk=iw[:1], rst_n=iw[1:2], ui_in=iw[2:10], uio_in=iw[10:], ena=ena,
                    uo_out=ow[:8], uio_out=ow[8:16], uio_oe=ow[16:])
    require(len(module["cells"]) == 2 and cells == {TOP: expected, SWITCH: {"ctrl": pg}},
            "Selected wrapper changed a pin or power switch control")


def exercise(resources, work, out, slot):
    mux = work / "tt-multiplexer"
    wrapper = mux / "rtl/tt_user_module.v"
    switch = mux / f"pg/{PDK}/{SWITCH}/src/{SWITCH}.v"
    bridge = out / "bridge.sv"
    bridge.write_text(fixture(slot["mux_id"], slot["blk_id"]))
    models = resources / f"pdk/{PDK}/libs.ref/sg13cmos5l_stdcell/verilog"
    for name, sha in PDK_MODELS.items():
        file_record(models, name, sha)
    files = [*(models / n for n in PDK_MODELS), work / f"projects/{TOP}/{TOP}.v", wrapper, switch, bridge]
    suite = resources / "tools/oss-cad-suite/bin"
    script = (f"read_verilog -sv -lib projects/{TOP}/{TOP}.v {switch.relative_to(work)}; "
              f"read_verilog -sv {wrapper.relative_to(work)}; hierarchy -check -top tt_user_module "
              f"-chparam MUX_ID {slot['mux_id']} -chparam BLK_ID {slot['blk_id']}; "
              "proc; write_json packed.json")
    with (out / "packed.log").open("x") as log:
        subprocess.run([suite / "yosys", "-p", script], cwd=work, stdout=log,
                       stderr=subprocess.STDOUT, check=True, timeout=90)
    shutil.copyfile(work / "packed.json", out / "packed.json")
    check_ports(read_json(out / "packed.json")["modules"]["tt_user_module"])
    executable, compilation = compile_model(suite / "iverilog", out, "selected", files)
    result = succession(suite / "vvp", executable, out / "selected.bin")
    require(result["trace"]["sha256"] == TRACE and result["trace"]["edges"] == 22323
            and result["exit_code"] == 0, "Packed wrapper changed the public trace")
    return dict(compile=compilation, wrapper=digest(wrapper), pins=43, packed=digest(out / "packed.json"),
                result=result)


def placement(tt, filename):
    design = tt.TinyTapeout(modules=str(filename))
    macros = design.die.get_sub_macros()
    leaf, = [m for m in macros if m.mod_name == TOP]
    switch, = [m for m in macros if m.inst_name == leaf.inst_name.removesuffix("tt_um_I") + "tt_pg_vdd_I"]

    def box(macro):
        return [int(v) for v in (macro.pos.x, macro.pos.y, macro.elem.width, macro.elem.height)]

    x, y, w, h = box(leaf)
    sx, sy, sw, sh = box(switch)
    require((w, h) == (1724160, 710640) and switch.mod_name == SWITCH and (sw, sh) == (9600, h)
            and switch.orient == leaf.orient and sy == y and max(sx-x-w, x-sx-sw) == 2880,
            "Unexpected outline or power switch placement")
    return dict(leaf_nm=box(leaf), switch_nm=box(switch), orientation=leaf.orient,
                instance=leaf.inst_name, switch=switch.mod_name)


def run(resources, snapshot, archive, out, design=FROZEN):
    import yaml

    require(out.is_relative_to(ROOT / "build") and not out.exists(), "Use a fresh attempt under build/")
    out.mkdir(parents=True)
    scratch = Path(tempfile.mkdtemp(prefix="pinwheel-27a-"))
    print("Local configuration copies", scratch, flush=True)
    write(out / "scratch.json", {"directory": str(scratch)})
    os.environ.update(TT_CONFIG=CONFIG, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
                      GIT_TERMINAL_PROMPT="0", GIT_LFS_SKIP_SMUDGE="1", PYTHONDONTWRITEBYTECODE="1",
                      PATH=str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"],
                      XDG_CACHE_HOME=str(out / "cache"), MPLCONFIGDIR=str(out / "mpl"),
                      YOWASP_CACHE_DIR=str(out / "yowasp"))
    for name in ("TT_MODULES", "GIT_DIR", "GIT_WORK_TREE", "PYTHONPATH"):
        os.environ.pop(name, None)
    preview = out / "preview"
    unpack(archive, preview, ARTIFACT)
    code = "from submission_parent import roundtrip, Path;import sys;roundtrip(*map(Path,sys.argv[1:3]),sys.argv[3])"
    subprocess.run([resources / "venv/bin/python", "-B", "-c", code, preview, out, design],
                   cwd=ROOT / "scripts", check=True, timeout=180)
    control, added = scratch / "control", scratch / "added"
    before = configure(snapshot, control, out)
    after = configure(snapshot, added, out, preview)
    comparison = compare_indexes(before, after)
    mux = added / "tt-multiplexer"
    sys.path.insert(0, str(mux / "py"))
    import tt

    def modules(path):
        return yaml.safe_load(path.read_text())["modules"]

    baseline = modules(control / "tt-multiplexer/cfg/modules_placed.yaml")
    selected = mux / "cfg/modules_placed.yaml"
    slot, = [m for m in modules(selected) if m["name"] == NAME]
    row = comparison["added"]
    address = 32 * slot["mux_id"] + slot["blk_id"]
    require((row["x"], row["y"], row["address"]) == (slot["x"], slot["y"], address)
            and sum(p["address"] == address for p in after) == 1,
            "Shuttle index does not select Pinwheel")
    raw, = [m for m in modules(mux / "cfg/modules.yaml") if m["name"] == NAME]
    constrained = out / "constrained.yaml"
    constrained.write_text(yaml.safe_dump(dict(modules=baseline + [raw])))
    fixed = out / "fixed.yaml"
    tt.ModulePlacer(tt.TinyTapeout.get_config(), str(constrained)).save_modules(str(fixed))
    alternative = check_slots(baseline, modules(fixed))
    pins = view_hashes(design)
    for name, sha in pins.items():
        file_record(preview / "tt_submission", name, sha)
    file_record(added / "projects" / TOP, TOP + ".v", pins[TOP + ".v"])
    report = dict(schema="pinwheel.local-parent.v2", sources=SOURCES, config=CONFIG, hosted=False,
                  design=design, pins=pins,
                  allocated=False, preview=digest(archive), geometry=digest(out / "geometry.json"),
                  index=comparison, automatic=placement(tt, selected), fixed=placement(tt, fixed),
                  preserved=len(baseline), alternative=alternative, wrapper=exercise(resources, added, out, slot))
    write(out / "report.json", report)
    print(f"Placed {TOP} with {len(baseline)} fixed macros and verified the automatic wrapper. Local only.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("resources", "snapshot", "preview", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    add_design(parser)
    args = parser.parse_args()
    run(args.resources.resolve(), args.snapshot.resolve(), args.preview.resolve(strict=True), args.out.resolve(),
        args.design)
