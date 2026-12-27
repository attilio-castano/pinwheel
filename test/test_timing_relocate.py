"""Independent checks of the four site chains used for the NOR bank."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_readback as tr
import timing_relocate as rel

LEF = "\n".join(f"MACRO {rel.PREFIX}{k} CLASS CORE ; SIZE 1.92 BY 3.78 ;" for k in ("tiehi", "buf_1"))


def component(name, key, slots):
    x, y, facing = slots[key]
    master = rel.master(name) if name in slots else rel.PREFIX + "buf_1"
    orient = {"R0": "N", "MX": "FS"}[facing]
    text = f"    - {name} {master} + SOURCE TIMING + PLACED ( {x} {y} ) {orient} ;"
    return master.encode(), text.encode()


def example(extra=False):
    bank, slots, shift = rel.layout(extra)
    old = {n.encode(): component(n, n, slots) for n in slots}
    new = {n.encode(): component(n, v, slots) for n, v in shift.items()}
    changes = dict(bank_sites=True, mixed=[], moves=[], edits=[], refill=[])
    for i, (p, (chain, _)) in enumerate(bank.items()):
        x, y, orient = slots[chain[0]]
        label = f"pw_delay_{i}"
        new[label.encode()] = component(label, chain[0], slots)
        changes["mixed"].append(dict(instance=label, pin=p, x=x, y=y, orient=orient, kind="buf_1"))
        changes["moves"].append(dict(rel.move(p, bank), distance_nm=23000))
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

    def test_bit_56_needs_its_own_tie_exchange_and_a_new_donor(self):
        old, new, changes = example(True)
        rel.verify(changes, True)
        moved = tr.footprints(old, new, old.keys() - new.keys(), new.keys() - old.keys(), changes, LEF)
        self.assertEqual(moved, old.keys() & new.keys())
        self.assertIn(b"engine.core._4546__9102", moved)
        self.assertEqual(len(changes["moves"]), 5)
        self.assertEqual(changes["moves"][1]["net"], "net10259")
        changes["moves"][1] = dict(rel.move("engine.frontend._1100_/D"), distance_nm=10000)
        with self.assertRaises(ValueError):
            rel.verify(changes, True)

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
