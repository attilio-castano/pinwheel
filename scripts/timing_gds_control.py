"""Explain the cell-library delta in the control streamout. No GDS writer."""
import argparse
from pathlib import Path

from streaming_8x4_e982_native import normalized_gds
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from submission_precheck import TOP, release
from timing_closure import BASE, fresh
from timing_views import libraries

MASTER = "sg13cmos5l_a21oi_1"
CONTACTS = [(x, 3700, x + 160, 3860) for x in (160, 640, 1120, 1600)]


def compare(directory, deps, out):
    import klayout.db as db

    require(db.__version__ == "0.30.8", "Use the pinned local precheck environment")
    require(directory.resolve() == directory and directory.parent == BASE, "Unexpected view tag")
    libraries(deps / "pdk")
    control = read_json(directory / "report.json")
    require(control["attempt"] is None and control["odb"] == release.ODB and control["control"] ==
            dict(same_cdl=True, same_lef=True, same_normalized_gds=False), "Expected the independent re-export")
    original, regenerated = deps / "views" / (TOP + ".gds"), directory / "design.gds"
    file_record(original.parent, original.name, release.GDS)
    file_record(directory, regenerated.name, control["files"][regenerated.name])
    require(normalized_gds(regenerated) == control["normalized_gds"], "Control streamout changed")
    a, b = db.Layout(), db.Layout()
    a.read(str(original))
    b.read(str(regenerated))
    same = lambda: db.LayoutDiff().compare(a, b, 0)
    require(a.dbu == b.dbu == 0.001 and a.top_cell().name == b.top_cell().name == TOP and not same(),
            "Unexpected GDS resolution, top or initial comparison")
    instances = sum(v.na * v.nb if v.is_regular_array() else 1 for v in b.top_cell().each_inst()
                    if v.cell.name == MASTER)
    require(instances == 63, "Unexpected affected instance count")
    # One in-memory comparison copy. Keep the original and derived files read-only.
    shapes = a.cell(MASTER).shapes(a.find_layer(6, 0))
    for box in CONTACTS:
        shapes.insert(db.Box(*box))
    require(same(), "Unexplained shape, transform, property or hierarchy change")
    require(digest(original) == release.GDS and digest(regenerated) == control["files"][regenerated.name],
            "GDS input changed")
    write(out / "report.json", dict(schema="pinwheel.timing-stream-control.v1", klayout=db.__version__,
                                     control=digest(directory / "report.json"), original=release.GDS,
                                     regenerated=digest(regenerated), added_boxes_nm=CONTACTS, layer=[6, 0],
                                     master=MASTER, instances=instances, comparison_equal_after_addition=True,
                                     qualified=False))
    print(out, "only difference", MASTER, instances, "instances,", len(CONTACTS), "contacts per cell")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--views", required=True)
    parser.add_argument("--deps", type=Path, required=True)
    args = parser.parse_args()
    compare(BASE / args.views, args.deps.resolve(strict=True), fresh(args.tag))
