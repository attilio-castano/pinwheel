"""Compare the 27a power-contact calculation to the December 25 job and project the fixed slot.

Read the published DEF and filled OASIS. No routing, electrical model or allocation.
Coordinates are integer nm throughout. The projection uses only the single-switch
VPWR family. Templates with separate VDPWR names stay outside this comparison.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from zipfile import ZipFile

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from submission_parent import NAME, ROOT, SOURCES, SWITCH, TOP, check_slots
from submission_precheck import FROZEN, add_design, view_hashes

# Public TinyTapeout/tinytapeout-ihp-27a/actions/runs/51764353844
ARCHIVES = {
    "macros": (17842811252, "820ec68a174790d3a0ddb687e306e3cd07a13c456b03f198961803e66cda112b"),
    "foundry_submission": (17842706256, "9815e36c9c0193d74107e62fc0c95f3d4048cb132d9a4e77c13e375da0275c50"),
    "GDS": (17842562601, "5af059cecc9722977398d02201c63ae31373754823e7748bdd122285aecc4c82"),
    "shuttle_index": (17842117890, "d52a3bc39ed8d9c49f511e1eb16a53e582879d377e94bcbffbc4d5703d10d653"),
}
PREFIX = "RUN_2026-12-25_09-53-47/final/def/"
PITCH = 79380


def nm(token):
    return round(float(token) * 1000)


def size(lef):
    pattern = r"\bSIZE\s+([\d.]+)\s+BY\s+([\d.]+)\s*;"
    return tuple(map(nm, re.search(pattern, lef).groups()))


def pads(lef, position, net):
    """Merge overlapping edge and full-height rectangles into one pad per rail."""
    x, y, orient = position
    require(orient in ("N", "S", "FN", "FS"), "Unsupported placement")
    w, h = size(lef)
    pin = re.search(rf"\bPIN\s+{net}\s+(.*?)END\s+{net}\b", lef, re.S)
    require(pin and set(re.findall(r"\bLAYER\s+(\w+)", pin[1])) == {"Metal4"}, "Expected Metal4 pin")
    extents = {}
    for rect in re.findall(r"\bRECT\s+([^;]+);", pin[1]):
        a, b, c, d = map(nm, rect.split())
        require(0 <= a < c <= w and 0 <= b < d <= h, "Pad outside macro")
        if orient in ("FN", "S"):
            a, c = w - c, w - a
        if orient in ("FS", "S"):
            b, d = h - d, h - b
        extents.setdefault((x + a, x + c), []).append((y + b, y + d))
    require(extents, "Absent power rectangles")
    result = []
    for (left, right), spans in sorted(extents.items()):
        start, end = min(spans)
        for lo, hi in sorted(spans):
            require(lo <= end, "Gap in power stripe")
            end = max(end, hi)
        result.append((left, start, right, end))
    return result


def rows(bottom, height, units):
    # ModulePowerStrapper._get_y_pos_width(), one digital power switch.
    offsets = {1: [0], 2: [-2, 0, 2], 4: range(-7, 8, 2)}
    return [bottom + height // 2 + step * (PITCH // 2) for step in offsets[units]]


def global_stripes(wires):
    matches = re.findall(r"TopMetal1 12000 \+ SHAPE STRIPE \( (\d+) (\d+) \) \( (\d+) (\d+) \)", wires)
    result = sorted((int(a), int(b), int(y)) for a, y, b, z in matches if y == z and int(b) - int(a) > 3000000)
    require(len(result) == 70 and all(b[2] - a[2] == PITCH for a, b in zip(result, result[1:])),
            "Unexpected parent grid")
    return result


def arrays(wires):
    pattern = r"Metal4 0 \+ SHAPE STRIPE \( (\d+) (\d+) \) (\w+)"
    return [(int(x), int(y), name) for x, y, name in re.findall(pattern, wires)]


def via_master(db, layout, name, cols, nrows):
    """Check every TopVia1 cut and the two landing rectangles in the actual cell."""
    master = layout.cell("VIA_" + name)
    require(master, "Missing via cell")
    cuts = master.shapes(layout.find_layer(125, 0))
    expected = {(840 * i - 420 * (cols - 1), 840 * j - 420 * (nrows - 1))
                for i in range(cols) for j in range(nrows)}
    require(cuts.size() == len(expected), "Wrong number of TopVia1 cuts")
    for shape in cuts.each():
        box = shape.bbox()
        require(shape.is_box() and box.width() == box.height() == 420, "Changed cut geometry")
        expected.remove((box.center().x, box.center().y))
    landings = []
    for layer in (50, 126):
        area = db.Region(master.shapes(layout.find_layer(layer, 0)))
        require(area.is_box(), "Unexpected via landing")
        landings.append(area.bbox())
    return landings


class Grid:
    def __init__(self, db, layout, special):
        self.db = db
        self.layout = layout
        self.special = special
        self.stripes = {k: global_stripes(special[k]) for k in ("vgnd", "vdpwr", "vapwr")}
        top_layer = layout.find_layer(126, 0)
        top = layout.top_cell()
        self.routes = {str(shape.bbox()) for shape in top.shapes(top_layer).each() if shape.is_path()}
        self.all_top = db.Region(top.begin_shapes_rec(top_layer))
        for rails in self.stripes.values():
            require(all(str(db.Box(a, y - 6000, b, y + 6000)) in self.routes for a, b, y in rails),
                    "Global stripes differ between DEF and OASIS")
        self.global_vias = {k: arrays(special[k]) for k in ("vgnd", "vdpwr")}
        self.masters = {}
        self.placed = Counter()
        for inst in layout.top_cell().each_inst():
            if inst.cell.name.startswith("VIA_"):
                for t in inst.cell_inst.each_trans():
                    self.placed[(t.disp.x, t.disp.y, inst.cell.name[4:])] += 1
        self.switched = {}
        for net, wires in special.items():
            if net.endswith(".vdpwr"):
                for _, _, name in arrays(wires):
                    if name.endswith("x31"):
                        self.switched[int(name.split("_")[-1].split("x")[0])] = name

    def contacts(self, role, rectangles, y_rows, net):
        # The ground and switch-input arrays are generated by pdngen.
        # The switch output and VPWR use the custom 27 µm straps.
        switched = role in ("VPWR", "GPWR")
        contacts = []
        for a, b, c, d in rectangles:
            x = ((a + c) // 10) * 5
            width = min(c - x, x - a) * 2
            if switched:
                cols = (width - 200 + 420) // 840
                name = self.switched[cols]
                nrows, half = 31, 13500
                where = y_rows
            else:
                cols = {1000: 1, 1500: 1, 2100: 2, 2810: 2, 3750: 3}[width]
                name = f"via4_5_{width}_12000_13_{cols}_840_840"
                nrows, half = 13, 6000
                where = [y for left, right, y in self.stripes[net]
                         if left <= a and c <= right and b <= y - half and y + half <= d]
            if name not in self.masters:
                self.masters[name] = via_master(self.db, self.layout, name, cols, nrows)
            bottom, top = self.masters[name]
            require(where and a <= x + bottom.left and x + bottom.right <= c, "Via outside Metal4 pad")
            for y in where:
                require(b <= y + bottom.bottom and y + bottom.top <= d
                        and -half <= top.bottom and top.top <= half, "Via outside strap or landing")
                contacts.append((x, y, name))
        return contacts

    def check(self, macro, pos, switch, spos, net=None):
        _, h = size(switch)
        units = {154980: 1, 313740: 2, 710640: 4}[h]
        y_rows = rows(spos[1], h, units)
        supply = pads(macro, pos, "VPWR") + pads(switch, spos, "GPWR")
        left = min(r[0] for r in supply) - 420
        right = max(r[2] for r in supply) + 420
        straps = [self.db.Box(left, y - 13500, right, y + 13500) for y in y_rows]
        groups = {}
        for role, lef, at, pin, parent in (
            ("VPWR", macro, pos, "VPWR", None), ("GPWR", switch, spos, "GPWR", None),
            ("VGND", macro, pos, "VGND", "vgnd"), ("switch_ground", switch, spos, "VGND", "vgnd"),
            ("switch_supply", switch, spos, "VPWR", "vdpwr"),
        ):
            rectangles = pads(lef, at, pin)
            hits = self.contacts(role, rectangles, y_rows, parent)
            if net is not None and parent:
                x, y, _ = at
                w, height = size(lef)
                observed = [p for p in self.global_vias[parent] if x <= p[0] < x + w and y <= p[1] < y + height]
                require(Counter(hits) == Counter(observed), f"Global contact mismatch on {net} {role}")
            if not parent:
                for x, _, name in hits:
                    top = self.masters[name][1]
                    require(left <= x + top.left and x + top.right <= right, "Switched strap too short")
            groups[role] = hits
        if net is not None:
            actual = arrays(self.special[net])
            require(Counter(groups["VPWR"] + groups["GPWR"]) == Counter(actual), "Switched contact mismatch")
            require(all(self.placed[p] == 1 for hits in groups.values() for p in hits),
                    "DEF contacts do not all occur once in the OASIS")
            require(all(str(box) in self.routes for box in straps), "Switched strap differs from OASIS")
        return groups, straps

    def clearance(self, strap):
        """Largest square expansion (5 nm grid) with no positive-area overlap."""
        low, high = -1, PITCH // 5
        while high - low > 1:
            mid = (low + high) // 2
            enlarged = self.db.Region(strap.enlarged(5 * mid))
            if (enlarged & self.all_top).is_empty():
                low = mid
            else:
                high = mid
        require(0 <= low < PITCH // 5 - 1, "Projected strap overlaps or has unbounded clearance")
        return 5 * low


def audit(assets, check, design=FROZEN):
    from streaming_8x4_hold_cap_parent_attachment import db, pins_in_drawing
    import yaml

    for key, (_, sha) in ARCHIVES.items():
        file_record(assets, key + ".zip", sha)
    with ZipFile(assets / "shuttle_index.zip") as z:
        raw = z.read("shuttle_index.json")
    index = json.loads(raw)
    local = read_json(check / "control.json")
    for item in local["projects"]:
        if item.get("type") == "group" and item["repo"] == local["repo"]:
            item["repo"] = index["repo"]
    require(index["commit"] == SOURCES["shuttle"][1] and index == dict(local, repo=index["repo"]),
            "Control differs from the official shuttle index")
    with ZipFile(assets / "foundry_submission.zip") as z:
        require(z.read("shuttle_index.json") == raw, "Different index in assembled layout")
        layout = db.Layout()
        layout.read_bytes(z.read("gds/TT2701.oas"))
    require(layout.dbu == 0.001 and layout.top_cell().name == "TT2701", "Wrong parent layout")
    with ZipFile(assets / "GDS.zip") as z:
        source = z.read(PREFIX + "tt_ihp_wrapper.def").decode()
    components = {name: (typ, (int(x), int(y), orientation)) for name, typ, x, y, orientation in re.findall(
        r"^\s*- (\S+\.tt_(?:um|pg_vdd)_I) (\S+) \+ FIXED \( (\d+) (\d+) \) (\w+) ;$", source, re.M)}
    nets = source[source.index("SPECIALNETS "):source.index("END SPECIALNETS")]
    grid = Grid(db, layout, dict(re.findall(r"^\s*- (\S+) (.*?);", nets, re.M | re.S)))
    counts = Counter()
    strap_count = 0
    controls = []
    with ZipFile(assets / "macros.zip") as archive:
        def lef(name):
            return archive.read("ol2/tt_top/lef/" + name + ".lef").decode()

        for name, (cell, pos) in components.items():
            if not name.endswith(".tt_um_I") or "PIN VPWR" not in lef(cell):
                continue
            pg, spos = components[name.replace("tt_um_I", "tt_pg_vdd_I")]
            contacts, straps = grid.check(lef(cell), pos, lef(pg), spos, name.replace("tt_um_I", "vdpwr"))
            strap_count += len(straps)
            counts.update({k: len(v) for k, v in contacts.items()})
            controls.append(cell)
        require(len(controls) == 48 and sum(counts.values()) == 1590, "Incomplete parent control")
        baseline = yaml.safe_load(archive.read("cfg/modules_placed.yaml"))["modules"]
        added = check_slots(baseline, yaml.safe_load((check / "fixed.yaml").read_text())["modules"])
        require((added["name"], added["x"], added["y"], added["width"], added["height"], added["pg_vdd"])
                == (NAME, 1, 15, 8, 4, "hp"), "Different fixed placement")
        switch = lef(SWITCH)
    # This location is also checked by the independent multiplexer placement.
    parent = read_json(check / "report.json")
    pins = view_hashes(design)
    require((parent["schema"] == "pinwheel.local-parent.v1" and design == FROZEN) or
            (parent["schema"] == "pinwheel.local-parent.v2" and parent["design"] == design and parent["pins"] == pins),
            "Different parent design")
    target = parent["fixed"]
    require(target["leaf_nm"] == [707520, 3462480, 1724160, 710640] and target["orientation"] == "FS"
            and target["switch_nm"] == [695040, 3462480, 9600, 710640] and target["switch"] == SWITCH,
            "Unexpected geometry in fixed experiment")
    leaf = check / "preview/tt_submission"
    for name, sha in pins.items():
        file_record(leaf, name, sha)
    actual = db.Layout()
    actual.read(str(leaf / (TOP + ".gds")))
    abstract = leaf / (TOP + ".lef")
    pins_in_drawing(actual, actual.top_cell(), abstract)
    proposed, straps = grid.check(abstract.read_text(), (707520, 3462480, "FS"), switch, (695040, 3462480, "FS"))
    cuts = {k: sum(grid.layout.cell("VIA_" + name).shapes(layout.find_layer(125, 0)).size()
                   for _, _, name in hits) for k, hits in proposed.items()}
    landings = {}
    for rail in ("VPWR", "VGND"):
        for _, _, name in proposed[rail]:
            box = grid.masters[name][0]
            landings[name] = [box.left, box.bottom, box.right, box.top]
    gaps = [grid.clearance(strap) for strap in straps]
    require(len(straps) == 8 and all(n > 0 for n in gaps)
            and {k: len(v) for k, v in proposed.items()} == dict(
                VPWR=280, VGND=315, GPWR=8, switch_ground=9, switch_supply=9),
            "Incomplete projected rail coverage")
    # Moving a strap up by 6 µm must create a positive-area overlap.
    shifted = straps[0].moved(0, 6000)
    require(not (db.Region(shifted) & grid.all_top).is_empty(), "Missed overlap control")
    return dict(schema="pinwheel.parent-power-projection.v2", control=sorted(controls), observed=dict(counts),
                design=design, pins=pins, parent=digest(check / "report.json"),
                projected={k: len(v) for k, v in proposed.items()}, contacts=proposed, fixed=target,
                leaf_metal4_landings_nm=landings,
                observed_straps=strap_count, projected_straps=list(map(str, straps)), projected_cuts=cuts,
                clearance_nm=gaps, shifted_strap_overlap=True,
                archives=ARCHIVES, routed=False, allocated=False, qualified=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("assets", "check", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    add_design(parser)
    args = parser.parse_args()
    out = args.out.resolve()
    require(out.is_relative_to(ROOT / "build") and not out.exists(), "Use a fresh directory under build/")
    out.mkdir(parents=True)
    result = audit(args.assets.resolve(), args.check.resolve(), args.design)
    write(out / "report.json", result)
    print(len(result["control"]), "observed projects", result["observed"])
    print("Projected arrays", result["projected"])
