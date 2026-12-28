"""Check input choices at the observed fast hold and slow setup limits."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_ingress as ti
import timing_launch as tl


def inputs(fast=-274798, slow_room=924814):
    rows = {}
    for pvt, rst in zip(ti.tc.PVT, [fast, -416009, -325604], strict=True):
        row = {k: ("sink", 50000, 50000) for k in [*ti.TARGET, "ena"]}
        row["rst_n"] = "sink", rst, slow_room
        for i, h in enumerate([-439436, -331657, -223124, 45776, 11798, 380549, 119601, -38773]):
            row[f"ui_in[{i}]"] = "sink", h, 8000000
        rows["stress-MIN-" + pvt] = row
    return rows


def proposals(raw, split=False):
    cases = ti.margins(raw, split)
    selected = {key: "pass" if all(min(case[key][1:]) >= 0 for case in cases.values()) else "none"
                for key in next(iter(cases.values()))}
    return ti.choose(selected, split)


class Ingress(unittest.TestCase):
    def test_early_host_launch_preserves_the_setup_and_internal_constraints(self):
        case = inputs()
        base = ti.margins(case, True)
        early = ti.margins(case, True, 110000)
        for key, row in base.items():
            for name, (sink, h, s) in row.items():
                self.assertEqual(early[key][name], (sink, h - 110000, s))
        with self.assertRaises(ValueError):
            ti.margins(case, True, -1)
        points = {"a/D": ("rst_n", -317899, 2000000), "b/D": ("reg/Q", 25000, 400000)}
        reset = {"min": {"a/D": -317899, "b/D": 40000}, "max": {"a/D": 3000000, "b/D": 3000000}}
        adjusted = ti.leaf_case(points, reset, 2500000, 0, 110000)
        self.assertEqual(adjusted["a/D"], ("rst_n", -157899, 2000000))
        self.assertEqual(adjusted["b/D"], points["b/D"])

    def test_priority_d3_has_a_different_cost_and_footprint(self):
        import timing_route_worker as worker
        import timing_readback as tr
        choices = {"a/D": ti.D3, "b/D": ti.D1, "c/D": "buf_close", "d/D": "buf_1"}
        priority, rest = worker.leaf_order(choices)
        self.assertEqual(priority, {"a/D": ti.D3, "c/D": "buf_1"})
        self.assertEqual(rest, {"b/D": ti.D1, "d/D": "buf_1"})
        self.assertEqual(worker.CELL_SITES[ti.D3] * worker.SITE, 4320)
        self.assertNotIn(ti.D3, ti.LEAVES)
        self.assertEqual(ti.tm.LONG_LEAF, {ti.D3: (190000, 950000)})
        tr.check_leaves({"leaves": [dict(pin=p, kind=k) for p, k in (priority | rest).items()]}, choices)

    def test_margin_launch_window(self):
        b = tl.limits(tl.parse(tl.benchmark("margin")))
        self.assertEqual(tl.range_fs(b, 0, 0), (451934, 2535400))
        self.assertEqual(tl.range_fs(b, 100000, 25000), (576934, 2435400))
        self.assertEqual([pin for _, pin in b["controlling"]], ["ui_in[0]", "ui_in[5]"])

    def test_return_launch_window(self):
        b = tl.limits(tl.parse(tl.benchmark("return")))
        self.assertEqual(tl.range_fs(b, 0, 0), (-32495, 2535400))
        self.assertEqual(tl.range_fs(b, 100000, 25000), (92505, 2435400))
        self.assertEqual([pin for _, pin in b["controlling"]], ["rst_n", "ui_in[5]"])

    def test_aperture_launch_window(self):
        b = tl.limits(tl.parse(tl.benchmark("aperture")))
        self.assertEqual(tl.range_fs(b, 0, 0), (-146894, 2535400))
        self.assertEqual(tl.range_fs(b, 100000, 25000), (-21894, 2435400))
        self.assertEqual([pin for _, pin in b["controlling"]], ["rst_n", "ui_in[5]"])

    def test_drive_launch_window(self):
        b = tl.limits(tl.parse(tl.benchmark("drive")))
        self.assertEqual(tl.range_fs(b, 0, 0), (-146895, 2535400))
        self.assertEqual(tl.range_fs(b, 100000, 25000), (-21895, 2435400))
        self.assertEqual([pin for _, pin in b["controlling"]], ["rst_n", "ui_in[5]"])

    def test_widen_launch_window(self):
        b = tl.limits(tl.parse(tl.benchmark("widen")))
        self.assertEqual(tl.range_fs(b, 0, 0), (-148044, 2535400))
        self.assertEqual(tl.range_fs(b, 100000, 25000), (-23044, 2435400))
        self.assertEqual([pin for _, pin in b["controlling"]], ["rst_n", "ui_in[5]"])

    def test_skew_launch_window(self):
        b = tl.limits(tl.parse(tl.benchmark("skew")))
        self.assertEqual(tl.range_fs(b, 0, 0), (-148052, 2535400))
        self.assertEqual(tl.range_fs(b, 100000, 25000), (-23052, 2435400))
        self.assertEqual([pin for _, pin in b["controlling"]], ["rst_n", "ui_in[5]"])

    def test_site_limited_launch_window(self):
        b = tl.limits(tl.parse(tl.benchmark("guard")))
        self.assertEqual(tl.range_fs(b, 0, 0), (-147465, 2535400))
        self.assertEqual(tl.range_fs(b, 100000, 25000), (-22465, 2435400))
        self.assertEqual([p for _, p in b["controlling"]], ["rst_n", "ui_in[5]"])

    def test_two_drivers_every_corner_and_pin(self):
        lines = [f"{g}-{c}\t{pin}\t-416009\t2535400" for g in tl.GROUPS
                 for c in ti.tc.CORNERS for pin in ti.tp.ORDER[1:]]
        lines[-1] = lines[-1].replace("-416009", "-439436")
        values = tl.parse("\n".join(lines))
        self.assertEqual(len(values), 324)
        bounds = tl.limits(values)
        self.assertEqual(tl.range_fs(bounds, 100000, 50000), (589436, 2435400))
        for invalid in (lines[1:], [*lines, lines[0]], [*lines[1:], lines[1]]):
            with self.assertRaises(ValueError):
                tl.parse("\n".join(invalid))
        with self.assertRaises(ValueError):
            tl.range_fs(bounds, -1, 0)

    def test_joint_fast_hold_and_slow_setup(self):
        extra, missing = proposals(inputs())
        self.assertFalse(missing)
        self.assertEqual(extra.pop("rst_n"), [ti.D3, ti.D1])
        self.assertEqual(extra, {f"ui_in[{i}]": [ti.D3] * n for i, n in enumerate([3, 2, 2, 1, 1, 0, 0, 1]) if n})
        self.assertNotIn("rst_n", proposals(inputs(-275000, 920000))[1])
        for raw in (inputs(-275001), inputs(slow_room=919999)):
            self.assertEqual(proposals(raw)[1], ["rst_n"])

    def test_register_only_requires_both_the_reset_estimate_and_cones(self):
        raw = inputs(slow_room=888615)
        estimates = {"3b": {key: {"gain": gain, "cost": cost}
                            for key, gain, cost in zip(ti.tr.CORNERS, [274566, 686265], [305891, 762726], strict=True)}}
        cones = {}
        for key, values in raw.items():
            _, h, s = values["rst_n"]
            cones[key.removeprefix("stress-")] = {"register": ["a/D", h + 30000, s],
                                                  "port": ["uo_out[0]", h, 7000000]}
        groups = {"stress": {"reset_classes": cones}}
        filtered = ti.register_cases(raw, groups, estimates)
        self.assertEqual(proposals(raw)[1], ["rst_n"])
        self.assertEqual(proposals(raw, True)[1], ["rst_n"])
        extra, missing = proposals(filtered, True)
        self.assertEqual(extra["rst_n"], [ti.D3, "buf_1"])
        self.assertFalse(missing)
        first = next(iter(estimates["3b"].values()))
        for name, value in (("gain", 269999), ("cost", 800001)):
            saved, first[name] = first[name], value
            with self.assertRaises(ValueError):
                ti.register_cases(raw, groups, estimates)
            first[name] = saved
        next(iter(cones.values()))["port"][1] += 100
        with self.assertRaises(ValueError):
            ti.register_cases(raw, groups, estimates)

    def test_no_clock_or_enable_delay(self):
        for pin in ("clk", "ena", "ui_in[8]"):
            with self.assertRaises(ValueError):
                list(ti.options(pin))
        raw = inputs()
        next(iter(raw.values())).pop("ui_in[0]")
        with self.assertRaises(ValueError):
            proposals(raw)

    def test_private_delays_use_the_limiting_setup_path(self):
        points = {p: ("rst_n", 0, s) for p, s in (("a/D", 2000000), ("b/D", 410000), ("c/D", 9000000))}
        reset = {"min": {"a/D": -317899, "b/D": -251000, "c/D": -244000, "uo_out[0]": -274798},
                 "max": {"a/D": 2750000, "b/D": 2500000, "c/D": 9000000}}
        rows = ti.leaf_case(points, reset, 1987000, 0)
        self.assertEqual(rows, {"a/D": ("rst_n", -47899, 1950000), "b/D": ("rst_n", 19000, 410000),
                                "c/D": ("rst_n", 26000, 1987000)})
        text = "a/D\t72899\t1925000\tdlygate4sd1_1\nb/D\t6000\t385000\tnone\nc/D\t-1000\t1962000\tkeep"
        self.assertEqual(ti.tc.verify_choices(text, {"example": rows}, ti.LEAVES, 25000)["b/D"], "none")
        points["c/D"] = ("b/Q", 24694, 9000000)
        self.assertEqual(ti.leaf_case(points, reset, 1987000, 0)["c/D"], ("b/Q", 24694, 1987000))

    def test_prediction_error_counts_pins_once_and_keeps_the_controlling_case(self):
        rows = [("a", "edited", "p/D", 0), ("a", "other", "x/D", -5),
                ("b", "other", "x/D", -20), ("b", "other", "y/D", 6)]
        metrics = ti.summarize(rows)
        self.assertEqual(metrics["edited"]["misses"], 0)
        self.assertEqual(metrics["other"], dict(checks=3, misses=2, pins=1, worst=[-20, "b", "x/D"]))

    def test_readback_checks_additional_private_delays(self):
        import timing_readback as tr
        extra = [{"pin": "a/D", "kind": ti.D1}, {"pin": "b/D", "kind": "buf_1"}]
        plan = {"a/D": ti.D1, "b/D": "buf_close"}
        tr.check_leaves({"leaves": extra}, plan)
        for bad in (extra[1:], extra + extra[:1], [extra[0], dict(extra[1], kind=ti.D1)]):
            with self.assertRaises(ValueError):
                tr.check_leaves({"leaves": bad}, plan)
        with self.assertRaises(ValueError):
            tr.check_leaves({"leaves": [dict(extra[0], pin=ti.tc.CRC)]}, {ti.tc.CRC: ti.D1})
