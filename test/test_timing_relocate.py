"""Independent checks of the four site chains used for the NOR bank."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_readback as tr
import timing_relocate as rel

LEF = "\n".join(f"MACRO {rel.PREFIX}{k} CLASS CORE ; SIZE 1.92 BY 3.78 ;" for k in ("tiehi", "buf_1"))


def component(name, key):
    x, y, facing = rel.SLOTS[key]
    master = rel.master(name) if name in rel.SLOTS else rel.PREFIX + "buf_1"
    orient = {"R0": "N", "MX": "FS"}[facing]
    text = f"    - {name} {master} + SOURCE TIMING + PLACED ( {x} {y} ) {orient} ;"
    return master.encode(), text.encode()


def example():
    old = {n.encode(): component(n, n) for n in rel.SLOTS}
    new = {n.encode(): component(n, v) for n, v in rel.SHIFT.items()}
    changes = dict(bank_sites=True, mixed=[], moves=[], edits=[], refill=[])
    for i, (p, (chain, _)) in enumerate(rel.BANK.items()):
        x, y, orient = rel.SLOTS[chain[0]]
        label = f"pw_delay_{i}"
        new[label.encode()] = component(label, chain[0])
        changes["mixed"].append(dict(instance=label, pin=p, x=x, y=y, orient=orient, kind="buf_1"))
        changes["moves"].append(dict(rel.move(p), distance_nm=23000))
    return old, new, changes


class Relocation(unittest.TestCase):
    def test_only_registered_chains_can_open_these_sites(self):
        old, new, changes = example()
        removed = old.keys() - new.keys()
        added = new.keys() - old.keys()
        self.assertEqual((len(removed), len(added)), (4, 4))
        self.assertEqual(len(rel.SHIFT), 3)
        self.assertEqual(tr.footprints(old, new, removed, added, changes, LEF), old.keys() & new.keys())
        for name in rel.SHIFT:
            master, final = new[name.encode()]
            bad = [(master, final.replace(b"FS ;", b"N ;").replace(b"N ;", b"FN ;")),
                   old[name.encode()], (b"sg13cmos5l_fill_4", final)]
            for element in bad:
                with self.assertRaises(ValueError):
                    tr.footprints(old, {**new, name.encode(): element}, removed, added, changes, LEF)
        with self.assertRaises(ValueError):
            tr.footprints(old, new, removed, added, dict(changes, bank_sites=False), LEF)

    def test_reset_and_placement_contract(self):
        _, _, changes = example()
        rel.verify(changes, True)
        with self.assertRaises(ValueError):
            rel.verify(changes, False)
        self.assertEqual(rel.move("engine.frontend._1104_/D")["pin"], "engine.core._1829_/D")
        self.assertEqual(rel.reset_distance((0, 0), (30960, 6890)), 35000)
        for field, key, wrong in (("mixed", "x", 0), ("moves", "distance_nm", 35001),
                                  ("moves", "kept", "fanout3544"), ("mixed", "kind", "dlygate4sd1_1"),
                                  ("moves", "net", "net0")):
            head, *rest = changes[field]
            with self.assertRaises(ValueError):
                rel.verify({**changes, field: [{**head, key: wrong}, *rest]}, True)
