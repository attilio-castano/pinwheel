"""Path pruning, Boolean matrix products, timing and wiring of the path board."""
from itertools import product
from math import gcd
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import crossings, path_cost as pc, relation_pins as pins, relations as rel
from collective.relation_rings import Rings
from collective.programs import binary


class Relations(unittest.TestCase):
    def test_support(self):
        diamond = rel.flip_path()
        history, fired = diamond.history()
        arithmetic = rel.path_counts(diamond)
        self.assertEqual([tuple(i for i in range(4) if x[i]) for x in arithmetic],
                         [tuple(sorted(v)) for v in history])
        self.assertEqual([x[0] for x in arithmetic[::3]], [1, 2, 4, 4])
        self.assertEqual([sum(col) for col in zip(*fired)], [3, 3, 3, 2, 3])

    def test_rank(self):
        for shape, answer in [((2, 1, 2), 10), ((2, 2, 2), 100), ((3, 2, 2), 484),
                              ((2, 1, 2, 1, 2), 28)]:
            self.assertEqual(pc.columns(shape), answer)
            self.assertEqual(pc.coefficients(shape)[1], answer)
        self.assertEqual(pc.bits([15, 16]*12+[15]), 5760)
        self.assertEqual(pc.bits([5, 6]*5+[5]), 297)

    def test_layouts(self):
        rng = Random(5616)
        checked = 0
        for p, q in product(range(1, 9), repeat=2):
            for lanes in range(gcd(p, q), p*q+2):
                rings = Rings(p, q, lanes)
                self.assertLessEqual(len(rings.taps()), lanes)
                self.assertLess((rings.height-1)*(lanes//rings.classes), rings.period)
                for b in range(4):
                    actual = sorted(pair for _, _, pair in rings.contacts(b))
                    self.assertEqual(actual, list(product(*(range(s) for s in rings.shape(b)))))
                stacks = tuple(tuple(binary(rng.randrange(2) for _ in range(p*q)) for _ in range(4))
                               for _ in range(2))
                rings.check(set(range(p)), stacks)
                checked += 1
        self.assertEqual(checked, 1312)

    def test_orbit_trap(self):
        pairs = {(t % 4, t % 6) for t in range(240)}
        self.assertEqual(len(pairs), 12)
        self.assertNotIn((0, 1), pairs)
        with self.assertRaisesRegex(RuntimeError, "residue"):
            Rings(4, 6, 1)
        rings = Rings(4, 6, 2)
        self.assertEqual(rings.height, 12)
        self.assertEqual(rings.check({0}, [("01"+"0"*22,)])[1], ("010000",))

    def test_cold_schedule(self):
        rings = Rings(15, 16, 60)
        boards = []
        for join in False, True:
            stacks = crossings.severed(rings, 24, join=join)
            board, want = rings.check(range(15), stacks)
            boards.append(board)
            self.assertEqual("1" in want[-1], join)
            self.assertTrue(all("1" in s for s in want[:-1]))
            for stack in stacks:
                self.assertTrue(all("0" not in s for s in rings.product(range(15), (stack,))))
            suffix = Rings(16, 15, 60).product(range(16), tuple(stack[1:] for stack in stacks))
            self.assertTrue("1" in suffix[-1])
        x, y = ("".join(b.words()) for b in boards)
        self.assertEqual(sum(a != b for a, b in zip(x, y, strict=True)), 1)
        self.assertEqual(boards[0].links, boards[1].links)
        images, hosts = pins.program(boards[0])
        self.assertEqual((len(images), 736+max(h.end for h in hosts)), (404, 2779))

    def test_visibility(self):
        net = rel.flip_path()
        states, events = net.history()
        _, hosts = pins.program(net)
        length = max(h.end for h in hosts)
        for delays in product(range(5), range(7), range(2)):
            wires, _ = pins.layout(net, *delays)
            _, hits, _, reads = pins.expected(net, wires, length)
            self.assertEqual(net.replies(states), reads)
            self.assertEqual([pins.count(net.n, x[-1]+4) for x in hits], list(map(sum, zip(*events))))
        for n in range(1, 100):
            self.assertTrue((pins.clamps(n)-1)*8 < 4+7*n <= pins.clamps(n)*8)
            for j in range(n+1):
                self.assertEqual(pins.count(n, pins.fall(n, j)), j)
        with self.assertRaisesRegex(RuntimeError, "completion"):
            pins.count(4, pins.fall(4, 0)+1)

    def test_reject_malformed(self):
        with self.assertRaisesRegex(RuntimeError, "driver"):
            rel.Board(2, ((0, 1, 0),), {0}, (("0",),), (None,))
        with self.assertRaisesRegex(RuntimeError, "transition"):
            rel.Board(2, ((0, 1, 1),), {1}, (("0",),), (None,))
        with self.assertRaisesRegex(RuntimeError, "lengths"):
            rel.Board(2, ((0, 1, 0),), {1}, (("0", "00"),), (0, 1))
        with self.assertRaisesRegex(RuntimeError, "matrix"):
            Rings(3, 4, 1).encode(("01",))
        with self.assertRaisesRegex(RuntimeError, "replies"):
            Rings(3, 4, 1).read(1, 2, ())
        with self.assertRaisesRegex(RuntimeError, "Delay"):
            pins.layout(rel.flip_path(), 6, 0, 0)


if __name__ == "__main__":
    unittest.main()
