"""Exercise joint budget bounds and coverage without a routed workspace."""
from pathlib import Path
from unittest.mock import patch
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_stress as ts


HOLD = "engine.core._0420_/D"
SETUP = "engine.core._0422_/D"
PATH = f"engine.core._0420_/Q\t{HOLD}\t{SETUP}"
PADS = f"rst_n\t{SETUP}\tui_in[5]"


def observations():
    return [f"{g}\t{c}\t25153\t402743\t" + (f"30100\t2535400\t{PATH}\t{PADS}" if g in ts.EXTERNAL
                                                  else f"-\t-\t{PATH}\t-\t-\t-")
            for g in ts.GROUPS for c in ts.tc.CORNERS]


class Stress(unittest.TestCase):
    def test_measured_clock_and_input_witnesses_at_the_limit(self):
        text = ts.benchmark("skew")
        rows, pads = ts.parse(text)
        self.assertEqual((len(rows), len(pads)), (198, 135))
        bounds = ts.limits(rows, pads)
        self.assertEqual(bounds, (275203, 19528506, 398052, 2535400))
        q = ts.capacity.benchmark("skew")
        ts.capacity.reconcile(q, bounds)
        where = ts.witnesses(text, points=q, channels=ts.launch.parse(ts.launch.benchmark("skew")))
        self.assertIn("engine.core._0653_/Q -> engine.core._0653_/D", where["hold"])
        self.assertIn("engine.frontend._1102_/D", where["setup"])
        self.assertIn("rst_n", where["pad_hold"])
        self.assertIn("ui_in[5]", where["pad_latest"])
        phase = ts.phase_plan(bounds, 20000000, 250000, 25000, 100000)
        self.assertEqual(phase["offsets"], (-23052, 2435400))
        for offset, expected in ((-23053, -1), (-23052, 0), (2435400, 0), (2435401, -1)):
            self.assertEqual(min(ts.margin(bounds, 20000000, 250000, 25000, 100000, offset).values()), expected)

    def test_site_limited_route_keeps_25_ps_at_every_loaded_endpoint(self):
        text = ts.benchmark("guard")
        points = ts.capacity.benchmark("guard")
        limits = ts.limits(*ts.parse(text))
        self.assertEqual(limits, (277166, 19540450, 397465, 2535400))
        where = ts.witnesses(text, points=points, channels=ts.launch.parse(ts.launch.benchmark("guard")))
        self.assertIn("engine.core._1787_/Q -> engine.core._1787_/D", where["hold"])
        self.assertIn("rst_n -> engine.frontend._0661_/D", where["pad_hold"])
        self.assertEqual(ts.margin(limits, 20000000, 250000, 25000, 100000),
                         dict(hold=2166, setup=184550, pad_hold=22465, pad_latest=2435400))
        regs = {p: v for p, v in points.items() if p.endswith("/D")}
        self.assertEqual(ts.capacity.bounds(regs), ((27166, "engine.core._1787_/D"),
                                                   (144360, "engine.frontend._1102_/D")))
        self.assertEqual(sum(h < 30000 for h, _ in regs.values()), 182)

    def test_chip_tables_include_the_complete_loaded_group(self):
        for name in ts.BENCHMARKS:
            text = ts.benchmark(name)
            chip, pads = ts.parse(text)
            self.assertEqual((len(chip), len(pads)), (126, 63) if name == "margin" else (198, 135))
            points = ts.capacity.benchmark(name) if name in ts.capacity.BENCHMARKS else None
            ts.witnesses(text, points=points, channels=ts.launch.parse(ts.launch.benchmark(name)))
            if points:
                ts.capacity.reconcile(points, ts.limits(chip, pads))
            with self.assertRaises(ValueError):
                ts.parse("\n".join(text.splitlines()[:-1]))

    def test_independent_chip_and_pad_witnesses(self):
        lines = observations()
        text = "\n".join(lines)
        pins = {HOLD: (25153, 505000), SETUP: (30000, 402743)}
        ports = {(g + "-" + c, p): (30100 + (p != "rst_n"), 2535400 + (p != "ui_in[5]"))
                 for g in ts.launch.GROUPS for c in ts.tc.CORNERS for p in ts.tp.ORDER[1:]}
        why = ts.witnesses(text, points=pins, channels=ports)
        self.assertIn(f"engine.core._0420_/Q -> {HOLD}", why["hold"])
        self.assertIn(SETUP, why["setup"])
        self.assertIn(f"rst_n -> {SETUP}", why["pad_hold"])
        self.assertIn("ui_in[5]", why["pad_latest"])
        # Keep all arithmetic unchanged while corrupting the declared paths.
        for before, after in (("_0420_/Q", "_0000_/Q"), (HOLD, SETUP), (SETUP, HOLD),
                              ("rst_n", "ena"), ("rst_n", "ui_in[5]"), ("ui_in[5]", "ui_in[4]")):
            with self.assertRaises(ValueError):
                ts.witnesses(text.replace(before, after), points=pins, channels=ports)
        ports["mux-" + ts.tc.CORNERS[-1], "rst_n"] = 30101, 2535401
        with self.assertRaises(ValueError):
            ts.witnesses(text, channels=ports)

    def test_choose_a_real_hold_path_and_separate_latest_input(self):
        points = {SETUP: ("ena", 30000, 402743), HOLD: ("engine.core._0420_/Q", 25153, 505000)}
        ports = {p: (SETUP, 30100 + (p != "rst_n"), 505000) for p in ts.tp.ORDER[1:]}
        windows = {p: dict(latest=[1100000, 1464600 - (p != "ui_in[5]")]) for p in ports}
        with patch.object(ts.ti, "ports", return_value=ports):
            row = ts.sample(points, "", windows)
            self.assertEqual(row[:4], (25153, 402743, 30100, 2535400))
            self.assertEqual("\t".join(row[4:]), PATH + "\t" + PADS)
            ports["rst_n"] = SETUP, 29994, 505000
            with self.assertRaises(ValueError):
                ts.sample(points, "", windows)

    def test_best_host_offset_against_every_small_integer_interval(self):
        for a in range(-1, 7):
            for b in range(-1, 7):
                bounds = 275000, 19725000, 275000 + a, b
                args = (bounds, 20000000, 250000, 25000)
                for j in range(9):
                    phases = [d for d in range(-8, 9) if min(ts.margin(*args, j, d).values()) >= 0]
                    plan = ts.phase_plan(*args, j)
                    if min(a, b) < 0:
                        self.assertIsNone(plan)
                        self.assertFalse(phases)
                        continue
                    self.assertEqual(plan["offsets"], (phases[0], phases[-1]) if phases else None)
                    self.assertEqual(0 in phases, j <= plan["aligned"])
                    self.assertEqual(plan["center"] in phases, j <= plan["radius"])
                    self.assertEqual(bool(phases), j <= plan["radius"])
        self.assertIsNone(ts.phase_plan(bounds, 19999999, 250000, 25000, 0))
        self.assertIsNone(ts.phase_plan(bounds, 30000000, 250001, 25000, 0))
        with self.assertRaises(ValueError):
            ts.phase_plan(bounds, 20000000, 250000, 25000, -1)

    def test_additional_loads_need_the_complete_cross_product(self):
        loads = [f"{g}\t{c}\t25001\t125000\t30200\t2300000\t{PATH}\t{PADS}"
                 for g in ts.load.PROFILES for c in ts.tc.CORNERS]
        lines = observations() + loads
        rows, pads = ts.parse("\n".join(lines))
        self.assertEqual((len(rows), len(pads)), (198, 135))
        self.assertEqual(ts.limits(rows, pads), (275001, 19625000, 280100, 2300000))
        for bad in (lines[:-1], lines[1:], lines + loads, loads, observations()[72:] + loads):
            with self.assertRaises(ValueError):
                ts.parse("\n".join(bad))

    def test_direct_launch_control_matches_the_loaded_subset_not_the_whole_chip_table(self):
        out = [f"{g}\t{c}\t26000\t82544\t144509\t2535400\t{PATH}\t{PADS}" for g in ts.load.PROFILES for c in ts.tc.CORNERS]
        text = "\n".join(observations() + out)
        result = dict(cases=72, endpoints=6051, hold_fs=26000, setup_fs=82544, failing_hold_endpoints=0,
                      failing_setup_endpoints=0)
        self.assertEqual(ts.validate_advance(text, result)["predicted_fs"], [26000, 82544])
        failed = text.replace("144509", "32495")
        direct = dict(result, hold_fs=-67505, failing_hold_endpoints=9)
        evidence = ts.validate_advance(failed, direct)
        self.assertEqual(evidence["observed_fs"], [-67505, 82544])
        self.assertEqual(evidence["failing_hold_endpoints"], 9)
        for bad in (dict(result, cases=71), dict(result, hold_fs=25994), dict(result, setup_fs=82538)):
            with self.assertRaises(ValueError):
                ts.validate_advance(text, bad)
        for bad in (text.replace("2535400", "99999"), "\n".join(observations())):
            with self.assertRaises(ValueError):
                ts.validate_advance(bad, result)

    def test_offset_charges_maximum_delay_and_preserves_alignment(self):
        b = 275000, 19625000, 283261, 2400000
        room = ts.margin(b, 20000000, 250000, 25000, 100000, 100000)
        self.assertEqual(room, dict(hold=0, setup=100000, pad_hold=8261, pad_latest=2200000))
        self.assertEqual(ts.margin(b, 20000000, 250000, 25000, 100000, 91738)["pad_hold"], -1)
        self.assertEqual(ts.margin(b, 20000000, 250000, 25000, 0, 2400001)["pad_latest"], -1)
        self.assertEqual(ts.margin(b, 20000000, 250000, 25000, 0, -8261)["pad_hold"], 0)
        self.assertEqual(ts.margin(b, 20000000, 250000, 25000, 0, -8261)["pad_latest"], 2400000)

    def test_exact_minima_can_come_from_four_different_cases(self):
        lines = observations()
        lines[2] = lines[2].replace("25153", "25011")
        lines[4] = lines[4].replace("402743", "25000")
        lines[-2] = lines[-2].replace("30100", "30101")
        lines[-1] = lines[-1].replace("2535400", "5100")
        rows, pads = ts.parse("\n".join(lines))
        self.assertEqual((len(rows), len(pads)), (126, 63))
        b = ts.limits(rows, pads)
        self.assertEqual(b, (275011, 19725000, 280100, 5100))
        for p, u, g, j, expected in (
                (20000000, 250000, 25000, 5100, dict(hold=11, setup=0, pad_hold=0, pad_latest=0)),
                (19999999, 250000, 25000, 5101, dict(hold=11, setup=-1, pad_hold=-1, pad_latest=-1)),
                (20000012, 250012, 25000, 0, dict(hold=-1, setup=0, pad_hold=5088, pad_latest=5100))):
            self.assertEqual(ts.margin(b, p, u, g, j), expected)
        for i in range(4):
            args = [20000000, 250000, 25000, 0]
            args[i] = -1
            with self.assertRaises(ValueError):
                ts.margin(b, *args)

    def test_reject_incomplete_or_impossible_observations(self):
        lines = observations()
        for bad in (lines[1:], [*lines, lines[0]], [*lines[1:], lines[-1]],
                    [*lines[:-1], lines[-1].replace("30100", "25147")],
                    [*lines[:-1], lines[-1].replace("30100", "-")],
                    [*lines[:-1], lines[-1].replace("muxpads", "muxoffset")],
                    [lines[0].replace("-\t-", "1\t1"), *lines[1:]]):
            with self.assertRaises(ValueError):
                ts.parse("\n".join(bad))

    def test_negative_projected_hold_cannot_be_fixed_by_a_long_cycle(self):
        lines = observations()
        lines[-1] = lines[-1].replace("30100", "-416009").replace("25153", "-416009")
        b = ts.limits(*ts.parse("\n".join(lines)))
        self.assertEqual(ts.margin(b, 50000000, 0, 0, 0)["hold"], -166009)
