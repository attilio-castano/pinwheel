"""Check the only allowed two-cell drive changes without a physical database."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_cut as cut
import timing_readback as readback
import timing_resize as resize

LEF = "\n".join(f"MACRO sg13cmos5l_{m} CLASS CORE ; SIZE {w} BY 3.78 ;" for m, w in (
    ("buf_1", "1.92"), ("buf_2", "2.40"), ("fill_1", "0.48")))


def component(name, master, x, y, orient):
    kind = "sg13cmos5l_" + master
    line = f"    - {name} {kind} + SOURCE TIMING + PLACED ( {x} {y} ) {orient} ;"
    return kind.encode(), line.encode()


def example():
    edits = dict(removed=[], resized=[], edits=[], refill=[])
    old, new, before, after = {}, {}, [], []
    for i, (name, (src, dst)) in enumerate(resize.NETS.items()):
        y = i * 3780
        filler = f"FILLER_{i}"
        old[name.encode()] = component(name, "buf_1", 960, y, "FN")
        old[filler.encode()] = component(filler, "fill_1", 480, y, "N")
        new[name.encode()] = component(name, "buf_2", 480, y, "FN")
        edits["removed"].append(filler)
        edits["resized"].append(dict(instance=name, x=480, y=y, filler=filler))
        before.append(f"sg13cmos5l_buf_1 {name} (.A({src}), .X({dst}));")
        before.append(f"sg13cmos5l_fill_1 {filler} ();")
        after.append(f"sg13cmos5l_buf_2 {name} (.A({src}), .X({dst}));")
    return old, new, "".join(before), "".join(after), edits


class Resize(unittest.TestCase):
    def test_two_sites_with_complete_footprints(self):
        old, new, _, _, changes = example()
        resize.verify(changes, list(cut.CELLS))
        remove = old.keys() - new.keys()
        self.assertEqual(readback.footprints(old, new, remove, {}, changes, LEF), new.keys())
        for cell in (("buf_2", 960, "FN"), ("buf_2", 480, "N"), ("buf_1", 480, "FN")):
            k, x, orient = cell
            modified = {**new, b"fanout1114": component("fanout1114", k, x, 0, orient)}
            with self.assertRaises(ValueError):
                readback.footprints(old, modified, remove, {}, changes, LEF)
        with self.assertRaises(ValueError):
            resize.verify(changes, [])
        with self.assertRaises(ValueError):
            resize.verify(changes, list(reversed(cut.CELLS)))
        changes["resized"][0]["filler"] = changes["resized"][1]["filler"]
        with self.assertRaises(ValueError):
            resize.verify(changes, list(cut.CELLS))
        with self.assertRaises(ValueError):
            readback.footprints(old, new, remove, {}, changes, LEF)

    def test_connections_and_masters_are_exact(self):
        _, _, before, after, changes = example()
        readback.netlist(before, after, changes)
        for bad in (after.replace("net27", "net28"), after.replace("buf_2", "buf_1", 1),
                    after.replace("fanout27", "fanout24")):
            with self.assertRaises(ValueError):
                readback.netlist(before, bad, changes)
