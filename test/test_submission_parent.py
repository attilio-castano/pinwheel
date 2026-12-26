"""Exercise the offline shuttle evidence checks without fetching a shuttle or running CAD."""
from copy import deepcopy
from itertools import combinations
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_parent as parent


class ParentTests(unittest.TestCase):
    def test_record_relocation_and_reject_changes_to_the_existing_list(self):
        old = dict(macro="existing", repo="upstream", commit="1" * 40, address=12, tiles="1x1")
        moved = dict(old, address=17)
        pinwheel = dict(old, macro=parent.TOP, repo=parent.LOCAL, commit="0" * 40, tiles="8x4", address=110)
        result = parent.compare_indexes([old], [moved, pinwheel])
        self.assertEqual(result["moved"], ["existing"])
        for candidate in ([pinwheel], [old], [old, pinwheel, pinwheel], [dict(old, commit="2" * 40), pinwheel],
                          [old, dict(pinwheel, repo="public")], [old, dict(pinwheel, tiles="4x4")]):
            with self.subTest(candidate=candidate), self.assertRaises(ValueError):
                parent.compare_indexes([old], candidate)

    def test_preserve_every_original_position_and_connection(self):
        original = [dict(name="one", x=4, y=3, analog={}), dict(name="two", x=6, y=3, analog={})]
        leaf = dict(name=parent.NAME, width=8, height=4)
        self.assertEqual(parent.check_slots(original, [leaf, *reversed(original)]), leaf)
        for changed in (dict(x=3), dict(analog={0: 2}), dict(name="two")):
            with self.assertRaises(ValueError):
                parent.check_slots(original, [dict(original[0], **changed), original[1], leaf])

    def test_all_pin_swaps_and_the_switch_enable_are_observable(self):
        ports = dict(iw=list(range(18)), ow=list(range(18, 42)), ena=[42], pg_ena=[43])
        pins = dict(clk=[0], rst_n=[1], ui_in=list(range(2, 10)), uio_in=list(range(10, 18)), ena=[42],
                    uo_out=list(range(18, 26)), uio_out=list(range(26, 34)), uio_oe=list(range(34, 42)))
        module = dict(ports={k: dict(bits=v) for k, v in ports.items()}, cells={
            "design": dict(type=parent.TOP, connections=pins),
            "switch": dict(type=parent.SWITCH, connections={"ctrl": [43]}),
        })
        parent.check_ports(module)
        positions = [(bits, i) for c in module["cells"].values()
                     for bits in c["connections"].values() for i in range(len(bits))]
        self.assertEqual(len(positions), 44)
        for (a, i), (b, j) in combinations(positions, 2):
            a[i], b[j] = b[j], a[i]
            with self.assertRaisesRegex(ValueError, "changed a pin"):
                parent.check_ports(module)
            a[i], b[j] = b[j], a[i]
        broken = deepcopy(module)
        broken["ports"]["iw"]["bits"][0] = "0"
        with self.assertRaisesRegex(ValueError, "Malformed"):
            parent.check_ports(broken)


if __name__ == "__main__":
    unittest.main()
