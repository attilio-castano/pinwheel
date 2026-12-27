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
        def model(case, key, *, alternate):
            if case and ("MAX-" in key or case == "mismatch"):
                return case, {}, {1: case == "mismatch"}, {"pin"}
            return "", {}, {1: False}, {"pin"}

        with patch.object(nets.pair, "circuit", model):
            nets.aligned_graphs("", "", "pvt")
            for case in ("mismatch", "max"):
                with self.assertRaises(ValueError):
                    nets.aligned_graphs("", case, "pvt")

    def test_direct_replay_and_wider_stress_have_different_semantics(self):
        audit = []
        early, late = 824539, 793659
        args = "INTERCONNECT", "pw_output_3_1/X", "uio_out[0]", 0, early, late, audit
        with self.assertRaises(ValueError):
            nets.tg.wire_hull(*args)
        self.assertEqual(nets.tg.directional_wire(*args), (early, late))
        self.assertTrue(audit[0]["directional"])
        for wrong in ("uio_out[1]", "q/D", "out", "q/A"):
            with self.assertRaises(ValueError):
                nets.tg.directional_wire(*args[:2], wrong, *args[3:])
        raw = f"a\t1\t2\t{early*95}\t{late*105}\ne\t2\tend\t0\t1\t0\t0\n"
        reweight = nets.td.reweight
        self.assertEqual(reweight(raw, 5, terminal="direct"), raw)
        self.assertIn(f"{early*94}\t{late*106}", reweight(raw, 6, terminal="direct"))
        self.assertIn(f"{late*95}\t{early*105}", reweight(raw, 5, terminal="enclose"))
        for graph, rate, mode in [(raw, 5, "reject"), (raw, 4, "direct"),
                                  (raw.replace("e\t2", "e\t4"), 6, "enclose"),
                                  (raw.replace("a\t", "c\t"), 6, "direct"),
                                  (raw.replace(str(early*95), str(2*early*95)), 5, "enclose")]:
            with self.assertRaises(ValueError):
                reweight(graph, rate, terminal=mode)

    def test_composing_the_two_envelopes_matches_a_single_pass(self):
        def source(n):
            return f"graph\t2\t3\t20\t1\na\t1\t2\t{n}\t{n+1}\ne\t2\tend\t0\t1\t{-n}\t{n}\n"

        a, b = [source(i) for i in (1, 3, 2)], [source(i) for i in (0, 4, 2)]
        self.assertEqual(nets.mix.hull([nets.mix.envelope(a), nets.mix.envelope(b)]),
                         nets.mix.hull(a + b))
        with self.assertRaises(ValueError):
            nets.mix.hull([a[0]])
