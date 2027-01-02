"""A single driver cannot have two different groups of co-drivers."""
from itertools import permutations, product
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]

from collective import flow_layout, fold, parallel, seven_pins, showcase, two_wires
from collective.dates import Date, first_free, nets, probe
from collective.demo_dates import reservations
from collective.slots import Tap
from examples.second_spare import radio


class Wiring(unittest.TestCase):
    def test_passive_boards(self):
        # Independently give each of three drivers a net number. Each of
        # four receivers chooses a net or an undriven input (3).
        possible = set()
        for drivers in product(range(3), repeat=3):
            masks = [sum(1 << i for i, d in enumerate(drivers) if d == j) for j in range(4)]
            possible.update(product(masks, repeat=4))

        # Now try every incidence matrix, including unrealizable ones.
        buses = [tuple(Tap(i, 0) for i in range(3) if mask >> i & 1) for mask in range(8)]
        for matrix in product(range(8), repeat=4):
            a, b, c, d = (buses[m] for m in matrix)
            wires = ((a, b), (c, d), ((), ()))
            if matrix not in possible:
                with self.assertRaisesRegex(RuntimeError, "short two nets"):
                    nets(wires)
                continue
            layout = nets(wires)
            self.assertEqual(len(layout), len(set(matrix)-{0}))
            got = [0]*4
            for pads, pins in layout.items():
                for chip, pin in pins:
                    got[2*chip+pin] = sum(1 << source for source, _ in pads)
            self.assertEqual(tuple(got), matrix)

    def test_order_delays_and_copies(self):
        one = (Tap(0, 0), Tap(1, 0))
        other = (Tap(1, 0, 3), Tap(0, 0))
        self.assertEqual(nets(((one, other), ((), ()))),
                         {((0, 0), (1, 0)): ((0, 0), (0, 1))})
        with self.assertRaisesRegex(RuntimeError, "Repeated driver"):
            nets((((Tap(0, 0), Tap(0, 0, 1)), ()),))
        with self.assertRaisesRegex(RuntimeError, "Missing driver"):
            nets((((Tap(1, 0),), ()),))

    def test_an_active_copy_is_not_a_passive_short(self):
        normal = seven_pins.links(7, 0, 0)
        copied = tuple((a, b+(Tap(0, 0),)) for a, b in normal)
        short = seven_pins.links(7, 0, 0, cross=True)
        self.assertEqual((len(nets(normal)), len(nets(short))), (2, 1))
        with self.assertRaisesRegex(RuntimeError, "short two nets"):
            parallel.bridge(copied)
        # Fault on 0 releases. Only 3 pulls down, which the copy never
        # delivers to both banks. The literal short reaches both.
        self.assertFalse(all(Tap(3, 0) in line for line in copied[1]))
        self.assertTrue(all(Tap(3, 0) in line for line in short[1]))

    def test_reservation_is_independent_of_argument_order(self):
        a, b = Date("a", 3), Date("b", 3)
        first = first_free(a, b)
        for order in permutations((first, a, b)):
            job = probe(first_free(*order), at=3).load({"a": 2, "b": 0})
            self.assertEqual(reservations(job), [(2, 3)])
        other = probe(first_free(first, b), at=1).load({"a": 2, "b": 0})
        self.assertFalse(reservations(other))

    def test_plans(self):
        source = flow_layout.source(49, 62, 2, showcase.BOOK)
        examples = [(radio().load({"a": 2, "b": 0}), (3, 6, 3)),
                    (flow_layout.install(*source, "flow"), (28, 78, 76)),
                    (flow_layout.install(*source, "public"), (21, 59, 58)),
                    (flow_layout.install(*source, "quiet"), (10, 30, 17)),
                    (fold.Table(1).install(8), (1, 6, 7)),
                    (two_wires.install().job, (2, 7, 14))]
        for job, expected in examples:
            lines = nets(job.wires)
            self.assertEqual((len(lines), sum(map(len, lines)), sum(map(len, lines.values()))), expected)
            self.assertEqual(job.budget()["nets"], len(lines))

    def test_compile_without_testbench(self):
        # Fresh interpreter. Even an indirect dependence on a simulator
        # or earlier experiment would make this authoring example fail.
        subprocess.run([sys.executable, "-I", "-S", "-B", "-c", """
import sys
sys.path.insert(0, "scripts")
for name in ("streaming_wire_cases", "streaming_rtl", "streaming_peers", "collective.bank",
             "collective.wires", "collective.bench", "collective.parallel", "collective.correspondence"):
    sys.modules[name] = None
from collective.dates import Date, first_free, probe, nets
job = probe(first_free(Date("a", 3), 0), at=1).load({"a": 2})
if len(nets(job.wires)) != 2 or job.budget()["words"] != 15:
    raise RuntimeError("Changed compiler output")
"""], cwd=ROOT, check=True, timeout=10)


if __name__ == "__main__":
    unittest.main()
