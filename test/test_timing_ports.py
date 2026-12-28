"""Test independent input timing against the actual chip and the shared contract."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_ports as ports


class PortTiming(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.samples = ports.slots.benchmark()
        cls.chip, cls.profiles, cls.controls = ports.gate.inputs(cls.samples, *ports.gate.benchmark("guard"))
        cls.all = ports.spread(cls.samples, False)
        cls.raw = ports.grouped(cls.all, cls.profiles, cls.controls)
        cls.bounds = ports.windows(cls.raw, 100)
        cls.zero = dict.fromkeys(ports.slots.PORTS, 0)

    def test_separate_launch_thresholds_and_counterexamples(self):
        plan = ports.earliest(self.bounds)
        self.assertEqual(plan, {**self.zero, "rst_n": 138, "ui_in[2]": 70, "ui_in[7]": 41})
        self.assertEqual(self.bounds["rst_n"][0], 13759924895)
        self.assertEqual(self.bounds["ui_in[2]"][0], 69849 * ports.FS)
        self.assertEqual(self.bounds["ui_in[7]"][0], 40866 * ports.FS)
        self.assertEqual(self.bounds["ui_in[4]"][0], -1553 * ports.FS)
        self.assertEqual(min(ports.margins(self.bounds, plan).values()), 134 * ports.FS)
        for pin, d in plan.items():
            if d:
                self.assertLess(ports.margins(self.bounds, {**plan, pin: d - 1})[pin], 0)
        self.assertLess(ports.margins(self.bounds, {**plan, "ui_in[5]": 2298})["ui_in[5]"], 0)

    def test_both_perturbations_and_every_input_must_pass_per_location(self):
        def counts(same, moves):
            return ports.breakdown(self.samples, same, self.profiles, self.controls, moves, 100)
        self.assertEqual(counts(True, self.zero), {(): 12})
        self.assertEqual(counts(False, self.zero), {
            (): 18, ("rst_n",): 1, ("rst_n", "ui_in[2]"): 4, ("rst_n", "ui_in[7]"): 1,
            ("rst_n", "ui_in[2]", "ui_in[7]"): 28})
        self.assertEqual(counts(False, {**self.zero, "rst_n": 138})[()], 19)
        self.assertEqual(counts(False, ports.earliest(self.bounds)), {(): 52})

    def test_controls_can_limit_pins_beyond_the_loaded_pairs(self):
        self.assertEqual(self.bounds["ui_in[1]"], (-22465 * ports.FS, 2435400 * ports.FS))
        changed = ports.grouped(self.all, self.profiles, self.controls + [(0, 10)])
        self.assertTrue(all(low >= 0 and high <= 10 for low, high in changed.values()))
        self.assertIsNone(ports.earliest(ports.windows(changed, 0)))
        self.assertIsNone(ports.earliest({**self.bounds, "rst_n": (1, ports.PS - 1)}))
        for bad in ({"rst_n": 10}, {**self.zero, "ena": 0}, {**self.zero, "rst_n": True}):
            with self.assertRaises(ValueError):
                ports.margins(self.bounds, bad)
        with self.assertRaises(ValueError):
            ports.windows(self.raw, -1)
        with self.assertRaises(ValueError):
            ports.grouped(self.all, self.profiles, [])

    def test_regrouping_always_recovers_the_common_offset_window(self):
        for name in ports.gate.BENCHMARKS:
            data = ports.gate.inputs(self.samples, *ports.gate.benchmark(name))
            for same in (True, False):
                _, _, lo, hi = ports.gate.region.limits(self.samples, same, *data)
                bounds = ports.grouped(ports.spread(self.samples, same), *data[1:])
                self.assertEqual((max(a for a, _ in bounds.values()), min(b for _, b in bounds.values())), (lo, hi))
