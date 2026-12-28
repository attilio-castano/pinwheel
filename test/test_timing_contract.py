"""One clock and launch setting must pass every included chip and host case."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_contract as gate

FS = gate.tg.FS
PS = gate.tb.PS


class Contract(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.slots = gate.slots.benchmark()
        cls.mixed = gate.mix.parse(gate.networks.benchmark("skew"))
        cls.header = "\t".join(gate.HEADER)
        # Positive synthetic chip slacks that leave the real mixed table active.
        cls.cases = ["\t".join(map(str, [rate, p, c, 35000, 300000, *([500000] * 9)]))
                     for rate, p, c in sorted(gate.CASES)]
        cls.loaded = gate.parse("\n".join([cls.header, *cls.cases]))
        cls.chip = {(k, c): (35000, 300000) for k in gate.stress.GROUPS + gate.load.PROFILES
                    for c in gate.tc.CORNERS}
        cls.pads = {k: (500000, 2800000) for k in cls.chip
                    if k[0] in gate.stress.EXTERNAL + gate.load.PROFILES}

    def test_missing_corner_rate_or_pin_and_wrong_minimum(self):
        head, *tail = self.cases
        for bad in ([], [head, head], [head.split("\t", 1)[1]], [head.replace("500000", "30000", 1)],
                    [head.replace("5\t", "7\t", 1)], [head.rsplit("\t", 1)[0]]):
            with self.assertRaises(ValueError):
                gate.parse("\n".join([self.header, *bad, *tail]))
        with self.assertRaises(ValueError):
            gate.parse(self.header.replace("rst_n", "ena"))

    def test_reference_and_both_family_reserves(self):
        first = next(iter(self.loaded))[1:]
        data = self.chip, self.pads
        chip, profiles, controls = gate.inputs(self.slots, self.loaded, data, self.mixed, 28, 4, 3)
        self.assertEqual(chip[(5, *first)], (257000 * FS, -19478000 * FS))
        self.assertEqual(chip[(6, *first)], (282000 * FS, -19453000 * FS))
        self.assertEqual((len(chip), len(controls)), (312, 135))
        self.assertEqual(sum(len(v) for _, v in profiles.values()), 1326)
        for changed in (({**self.chip, first: (35001, 300000)}, self.pads),
                        (self.chip, {**self.pads, first: (499999, 2800000)})):
            with self.assertRaisesRegex(ValueError, "Different reference"):
                gate.inputs(self.slots, self.loaded, changed, self.mixed)
        with self.assertRaises(ValueError):
            gate.inputs(self.slots, self.loaded, data, self.mixed, six_guard=-1)

    def test_fixed_controls_may_limit_either_end_of_the_window(self):
        chip, channels, controls = gate.inputs(self.slots, self.loaded, (self.chip, self.pads), self.mixed)
        raw = gate.region.limits(self.slots, False, chip, channels, controls)
        self.assertEqual(gate.region.window(raw, guard=0), (13931393965, 2297450 * FS))
        tightened = gate.region.limits(self.slots, False, chip, channels, [*controls, (200 * PS, 1000 * PS)])
        self.assertEqual(gate.region.window(tightened, guard=0), (150 * PS, 900 * PS))
        failed = gate.region.limits(self.slots, True, {**chip, "bad": (249 * PS, 0)}, channels, controls)
        self.assertIsNone(gate.region.window(failed, guard=0))

    def test_every_witness_agrees_with_the_native_input_bounds(self):
        self.assertEqual(gate.PATHS.keys(), gate.BENCHMARKS.keys())
        for name in gate.BENCHMARKS:
            obs = gate.benchmark(name)
            measured, labels = gate.explain(name, obs[0])
            for params in ((25, 1, 0), (0, 0, 75), (150, 0, 0), (0, 250, 0)):
                data = gate.inputs(self.slots, *obs, *params)
                for same in (True, False):
                    bounds, paths = gate.witnesses(self.slots, same, obs, measured, labels, *params)
                    self.assertEqual(bounds, gate.region.limits(self.slots, same, *data))
                    self.assertEqual(set(paths), {"early", "late", "hold", "setup"})
                    if name == "skew" and params == (25, 1, 0):
                        self.assertIn("engine.frontend._0919_/D@1", paths["hold"])
                        self.assertIn("engine.frontend._1102_/D  6%", paths["setup"])
                        self.assertIn("rst_n -> engine.core._2587_/D", paths["early"])
                        self.assertIn("full (1, 16)" if same else "full (26, 19)", paths["early"])

    def test_reject_missing_repeated_or_wrong_launch_witness(self):
        loaded = gate.benchmark("skew")[0]
        measured = gate.stress.cases(gate.stress.benchmark("skew"))[2]
        raw = (gate.tc.ROOT / "test/fixtures/streaming-8x4-timing/skew-paths.tsv").read_text()
        first, tail = raw.split("\n", 1)
        fields = first.split("\t")
        replacements = [*fields[:3], "ena" if fields[3] != "ena" else "rst_n", *fields[4:]]
        for bad in (tail, first + "\n" + raw, "\t".join(replacements) + "\n" + tail,
                    first.rsplit("\t", 1)[0] + "\n" + tail):
            with self.assertRaises(ValueError):
                gate.parse_paths(bad, loaded, measured)

    def test_guard_requires_a_measured_launch_across_locations(self):
        obs = gate.benchmark("guard")
        data = gate.inputs(self.slots, *obs)
        same = gate.region.limits(self.slots, True, *data)
        other = gate.region.limits(self.slots, False, *data)
        self.assertEqual(same[:2], (252166 * FS, 19742459 * FS))
        self.assertEqual(gate.region.window(same, guard=0), (-540075105, 243350000000))
        self.assertEqual(gate.region.window(other, guard=0), (13759924895, 229745000000))
        self.assertEqual(gate.region.window(same, guard=2)[0], -340075105)
        self.assertIsNone(gate.region.window(same, guard=3))
        labels = gate.explain("guard", obs[0])
        measured, paths = gate.witnesses(self.slots, False, obs, *labels, 25, 1, 0)
        self.assertEqual(measured, other)
        self.assertIn("_1787_/Q -> engine.core._1787_/D", paths["hold"])
        self.assertIn("_1102_/D  6%", paths["setup"])
        self.assertIn("rst_n -> engine.core._4366_/D", paths["early"])
        self.assertIn("full (26, 19)", paths["early"])
        self.assertIn("ui_in[5]", paths["late"])

    def test_cross_row_result_as_a_direct_intersection(self):
        examples = [(self.loaded, (self.chip, self.pads), self.mixed)]
        examples.extend(gate.benchmark(name) for name in gate.BENCHMARKS)
        for loaded, measured, mixed in examples:
            for g, m, six in ((25, 1, 0), (28, 4, 3)):
                rows, profiles, controls = gate.inputs(self.slots, loaded, measured, mixed, g, m, six)
                h, s, ph, late = gate.stress.limits(*measured)
                for same in (False, True):
                    envelope = gate.slots.envelope(self.slots, same)
                    # Take the worst requirements from the three separate families.
                    peak, cycle, lo, hi = gate.region.limits(self.slots, same, rows, profiles, controls)
                    base = gate.region.inputs(mixed, self.slots, 5)
                    a, b, c, d = gate.region.limits(self.slots, same, *base)
                    self.assertEqual(peak, min((h - 1000 * g) * FS, a - m * PS,
                                                min(x[0] + 250000 - 1000 * six for k, x in loaded.items()
                                                    if k[0] == 6) * FS))
                    self.assertEqual(cycle, max((s + g * 1000) * FS, b + m * PS,
                                                 max(19750000 - x[1] + six * 1000 for k, x in loaded.items()
                                                     if k[0] == 6) * FS))
                    worst = max((g * 1000 - ph) * FS, c + m * PS)
                    for (rate, _, corner), (_, _, holds) in loaded.items():
                        for pin, value in holds.items():
                            key = corner.split("-", 1)[1], pin
                            advance = self.slots[gate.slots.SELECTED][key][0] - envelope[key][0][0]
                            guard = 1000 * (g if rate == 5 else six)
                            worst = max(worst, (advance - value - 250000 + guard) * FS)
                    self.assertEqual((lo, hi), (worst, min(late * FS, d)))
