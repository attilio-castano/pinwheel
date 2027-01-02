"""Check both the offer test and the final veto aperture."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.compatibility import Roles
from collective.final_pins import distributed
from collective.final_veto import BOOT, DRAIN
from collective.window import Window
from collective.window_pins import staggered


class SamplingWindow(unittest.TestCase):
    def test_centers(self):
        words = ["".join(v) for v in product("012", repeat=2)]
        for c in (1, 2, 3):
            w = Window(c, (0, c), ((c, 0), (0, c)))
            self.assertEqual(w.skew(), c)
            self.assertEqual([len(im.words) for im in w.programs()], [5]*8)
            for a, b in product(words, repeat=2):
                w.predict(Roles((a, b)))

    def test_path_delays(self):
        for c in (1, 2, 3):
            for p in range(c+1):
                for left, right in product(range(c-p+1), range(c+p+1)):
                    w = Window(c, (0, p), ((0, left), (right, 0)))
                    for a in ("020", "021", "200"):
                        w.predict(Roles((a, "202")))
                        w.predict(Roles(("202", a)))

    def test_exact_limit(self):
        for c in (1, 2, 3):
            w = Window(c, (0, 0), ((0, c+1), (0, 0)))
            self.assertEqual(w.ticks(Roles(("0", "2")))[1], "00")
            self.assertEqual(w.ticks(Roles(("1", "0")))[1], "10")
            with self.assertRaises(RuntimeError):
                w.predict(Roles(("0", "2")))

    def test_asymmetric(self):
        w = staggered()
        self.assertEqual({w.phases[i]-w.phases[j]-d for i, ds in enumerate(w.delays)
                          for j, d in enumerate(ds)}, {-1, 0, 1})
        self.assertEqual({d for row in w.delays for d in row}, {0, 1, 2})
        self.assertEqual(w.predict(distributed(64, False))[1], "1"*31)
        self.assertEqual(w.predict(distributed(64))[1], "0"*31)
        self.assertEqual(BOOT+w.deadline(4096)+max(w.phases)+DRAIN, 18954)
