"""The second extraction must add coverage without dropping a single observation."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_networks as nets


class Networks(unittest.TestCase):
    def test_enlargement_at_each_pin_and_polarity_class(self):
        first = {"p": (-1, 10, "D@0", "Q")}
        nets.nested({"p": (-2, 10, "D@1", "Q")}, first)
        for bad in ({}, {"p": (0, 10)}, {"p": (-2, 9)}, {"q": (-2, 10)}):
            with self.assertRaises(ValueError):
                nets.nested(bad, first)
        base = {"r/D": ("q/Q", 1, 8)}
        narrow = {"r/D": ("q/Q", 2, 6)}
        wide = {"r/D": ("other/Q", 1, 6)}
        nets.contain(wide, base, [narrow] * 3)
        for bad in ([base] * 2, [base, base, {}], [base, base, {"r/D": ("q/Q", 1, 5)}]):
            with self.assertRaises(ValueError):
                nets.contain(wide, base, bad)
        with self.assertRaises(ValueError):
            nets.contain(narrow, base, [narrow] * 3)

    def test_matching_transition_identities_and_max_control(self):
        def model(case, key):
            if case and ("MAX-" in key or case == "mismatch"):
                return case, {}, {1: case == "mismatch"}, {"pin"}
            return "", {}, {1: False}, {"pin"}

        with patch.object(nets.pair, "circuit", model):
            nets.aligned_graphs("", "", "pvt")
            for case in ("mismatch", "max"):
                with self.assertRaises(ValueError):
                    nets.aligned_graphs("", case, "pvt")

    def test_composing_the_two_envelopes_matches_a_single_pass(self):
        def source(n):
            return f"graph\t2\t3\t20\t1\na\t1\t2\t{n}\t{n+1}\ne\t2\tend\t0\t1\t{-n}\t{n}\n"

        a, b = [source(i) for i in (1, 3, 2)], [source(i) for i in (0, 4, 2)]
        self.assertEqual(nets.mix.hull([nets.mix.envelope(a), nets.mix.envelope(b)]),
                         nets.mix.hull(a + b))
        with self.assertRaises(ValueError):
            nets.mix.hull([a[0]])
