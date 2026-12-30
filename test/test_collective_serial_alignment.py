"""A single text, including the effect of wiring changes, padding and drain."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import alignment as al, serial_alignment as serial
from collective.serial_alignment_pins import network


class SerialAlignment(unittest.TestCase):
    def test_small(self):
        for m, n in product(range(1, 4), range(1, 5)):
            for a in product("01", repeat=m):
                for b in product("01", repeat=n):
                    p, t = "".join(a), "".join(b)
                    first = serial.check(p, t)
                    second = serial.check(p, t, "1"*(2*m+1))
                    self.assertEqual(first[m+1:m+1+n], second[m+1:m+1+n])

    def test_content(self):
        rng = Random(718355)
        for m, n in ((1, 2), (9, 7), (5, 65), (15, 32), (8, 128), (24, 37)):
            p = al.binary(rng.getrandbits(1) for _ in range(m))
            t = al.binary(rng.getrandbits(1) for _ in range(n))
            serial.check(p, t, al.binary(rng.getrandbits(1) for _ in range(2*m+1)))

    def test_resident_pattern(self):
        p = "010010"
        n = 9
        word = serial.plan(p, "1"*n)
        changed = serial.plan(p, "0"*n)
        first = network(p, n+1, [word], None)
        second = network(p, n+1, [changed], 2)
        self.assertEqual([im.words for im in first[0]], [im.words for im in second[0]])
        self.assertEqual([s.frames for s in first[1][1:]], [s.frames for s in second[1][1:]])
        self.assertEqual([i for i, (a, b) in enumerate(zip(first[2], second[2])) if a != b], [7])

    def test_joint(self):
        p = "1010010110100101"
        rows = tuple(al.binary(x == "1" or j % 3 != k for j, x in enumerate(p)) for k in range(3))
        self.assertEqual(serial.joint(p, rows), p)
        self.assertEqual(tuple(al.optimum(al.equality(p, t))[-1][-1] for t in rows), (12, 10, 10))

    def test_reject(self):
        for p, t, pad in (("1", "", None), ("1", "10", "1"), ("q", "0", None),
                          ("0", "0"*65532, None)):
            with self.assertRaises(RuntimeError):
                serial.plan(p, t, pad)


if __name__ == "__main__":
    unittest.main()
