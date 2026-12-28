"""Boundary timing in SDC fs, with no inferred offset or duplicate delay charge."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_arrivals as host


class Arrivals(unittest.TestCase):
    def test_round_trip_requires_every_input_and_corner(self):
        source = host.projected("all", 250, 100)
        text = host.render(source)
        header, first, rest = text.split("\n", 2)
        self.assertEqual(source, host.parse(text))
        for bad in (text.replace("fs", "ps"), header + "\n" + rest, text + first + "\n",
                    text.replace("rst_n", "rst", 1), text.replace("rst_n", "rst_n ", 1),
                    text.replace(first, first + "\t0")):
            with self.assertRaises(ValueError):
                host.parse(bad)
        key = host.ORDER[0]
        for times in ((4, -1), ("1.0", "3000"), ("+1", "5"), (0, "5_000")):
            with self.assertRaises(ValueError):
                host.parse(host.render({**source, key: times}))

    def test_projection_adds_offset_once_and_spreads_both_ends(self):
        for scope in ("row", "selected", "all"):
            center = host.projected(scope, 0, 0)
            other = host.projected(scope, 50, 100)
            self.assertEqual(other, {k: (a-50000, b+150000) for k, (a, b) in center.items()})
        with self.assertRaises(ValueError):
            host.projected("all", 120, -1)

    def test_inward_rounding_on_both_sides_of_zero(self):
        key = host.ORDER[0]
        for hold in (-100001, -1, 0, 1, 99999, 100000, 100001):
            data = None, {key: (0, [hold + 250*host.tb.PS])}, None
            first, last = host.thresholds(data)[key]
            self.assertGreaterEqual(first*host.tg.FS + hold, 0)
            self.assertLess((first-1)*host.tg.FS + hold, 0)
            self.assertEqual(last, 4000000)

    def test_measured_macro_bounds_and_three_failing_pins(self):
        data = host.benchmark("guard")
        limits = host.thresholds(data)
        fast = host.tc.PVT[0]
        self.assertEqual(limits[fast, "rst_n"], (-513450, 4000000))
        self.assertEqual(limits[fast, "ui_in[2]"], (-594401, 4000000))
        self.assertEqual(limits[fast, "ui_in[7]"], (-411834, 4000000))
        self.assertEqual(sum(len(v) for _, v in data[1].values()), 2298)
        for scope, offset, pins in (("row", 0, set()), ("all", 0, {"rst_n", "ui_in[2]", "ui_in[7]"}),
                                    ("all", 137, {"rst_n"}), ("all", 138, set())):
            rows = host.projected(scope, offset, 100)
            missed = {k for k, (a, b) in rows.items() if a < limits[k][0] or b > limits[k][1]}
            self.assertEqual(missed, {(fast, pin) for pin in pins})

    def test_missing_corner_and_replaced_launch_fail(self):
        text = (host.tc.ROOT / "test/fixtures/streaming-8x4-timing/guard-arrivals.tsv").read_text()
        first, rest = text.split("\n", 1)
        bad = first.split("\t")
        bad[3] = "-123456"
        for source in (rest, first + "\n" + text, text.replace(first, "\t".join(bad)),
                       text.replace(first, first + "\textra"), text.replace("engine.core.", "other.")):
            with self.assertRaises(ValueError):
                host.model("guard", source)

    def test_reset_and_both_polarities_are_required(self):
        base = ("set input_delay_value [expr $::env(CLOCK_PERIOD) * $::env(IO_DELAY_CONSTRAINT) / 100]\n"
                "set_input_delay -max $input_delay_value -clock $clocks $all_inputs_wo_clk_rst\n")
        edge = base + "set_input_delay -min 0.2 -clock $clocks $all_inputs_wo_clk_rst"
        self.assertEqual(host.sdc_times(edge)["rst_n"], 200000)
        spec = base + "set_input_delay -min 0.0 -clock $clocks [get_ports {ena uio_in[0]}]\n"
        for pin in host.slots.PORTS:
            for edge in ("rise", "fall"):
                spec += f"set_input_delay -{edge} -min -0.124321 -clock $clocks [get_ports {{{pin}}}]\n"
        self.assertEqual(set(host.sdc_times(spec).values()), {-124321})
        for bad in (spec.replace("rst_n", "rst"), spec.replace("-0.124321", "-0.124320", 1),
                    spec.replace("-fall", "-rise", 1), spec.replace("-max", "-min", 1)):
            with self.assertRaises(ValueError):
                host.sdc_times(bad)
