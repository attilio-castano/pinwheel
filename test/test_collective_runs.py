"""Window counts, differences, timing limits and negative controls."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.runs import (common, credits, decode, differences, origin,
                             sender, stage, statistics, trace)


class Runs(unittest.TestCase):
    def test_words(self):
        self.assertEqual(tuple(sender().words), (0x80400c00801, 2))
        self.assertEqual(tuple(stage().words), (0x403c000010000001, 2))

    def test_windows(self):
        for k in range(1, 11):
            for bits in product("01", repeat=k):
                x = "".join(bits)
                _, waves, stops = trace(x, k)
                direct = tuple(sum("0" not in x[i:i+d] for i in range(k-d+1))
                               for d in range(1, k+1))
                self.assertEqual(decode(stops, k), direct)
                self.assertEqual(statistics(x, k), direct)
                self.assertEqual(differences(differences(direct+(0, 0))),
                                 tuple(x.split("0").count("1"*d) for d in range(1, k+1)))
                for i, wave in enumerate(waves):
                    pulses = tuple(1-wave[343+4*j] for j in range(k))
                    self.assertEqual(sum(pulses), direct[i])

    def test_controls(self):
        x = common(("1110111", "1111101"))
        self.assertEqual(x, "1110101")
        self.assertEqual(statistics(x, 5), (5, 2, 1, 0, 0))
        for options in [{"late": 1}, {"pad": False}]:
            with self.assertRaises(RuntimeError):
                decode(trace(x, 5, **options)[2], len(x))
        self.assertEqual(decode(trace(x, 5, start=249)[2], len(x)), (4, 1, 0, 0, 0))
        self.assertEqual(decode(trace(x, 5, subtract=1)[2], len(x)), (6, 3, 2, 1, 1))

    def test_limit(self):
        self.assertEqual(credits(65534, 3), (65535, 65534, 65533))
        with self.assertRaises(RuntimeError):
            credits(65535, 1)
        with self.assertRaises(RuntimeError):
            credits(3, 4)
        with self.assertRaises(RuntimeError):
            decode((origin(4)-20,), 4)
        with self.assertRaises(RuntimeError):
            differences((1, 2))
