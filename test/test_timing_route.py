"""Site and selection controls independent of OpenDB and retained evidence."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_route as route
from timing_route_worker import Sites, SITE, HEIGHT


class ShiftPaths(unittest.TestCase):
    def test_order_type_and_polarity_of_every_delay_are_required(self):
        import timing_measure as tm
        from unittest.mock import patch
        crc = tm.tc.CRC
        rows = [dict(pin=crc, instance="pw_delay_8", kind="buf_1"),
                dict(pin="other/D", instance="pw_delay_11", kind="buf_1"),
                dict(pin=crc, instance="pw_delay_17", kind="dlygate4sd1_1")]
        paths = tm.path_delays(rows)
        self.assertEqual(paths, {crc: [("pw_delay_8", "buf_1"), ("pw_delay_17", "dlygate4sd1_1")]})
        a = " 0.1 ^ pw_delay_8/X (sg13cmos5l_buf_1)\n"
        b = " 0.4 ^ pw_delay_17/X (sg13cmos5l_dlygate4sd1_1)\n"

        def check(body):
            log = "PINWHEEL_SHIFT crc rise\n" + body + "PINWHEEL_ELECTRICAL_COMPLETE fast\n"
            with patch.object(tm.shifts, "read_paths", return_value={"crc": True}):
                return tm.shift_checks(log, "fast", paths)

        self.assertEqual(check(a + b), {"crc": True})
        for invalid in (b, a, b + a, a + a + b, a + b.replace("^", "v"),
                        a + b.replace("_17", "_27"), a + b.replace("sd1", "sd2")):
            with self.assertRaises(ValueError):
                check(invalid)


class Placement(unittest.TestCase):
    def test_setup_limited_pins_get_priority(self):
        import timing_placement as p
        import timing_closure as tc
        times = {"a": {"r/D": ("a/Q", 5963, 575518)}}
        proposed = tc.verify_choices("r/D\t9037\t560518\tbuf_close", times, tc.LOCAL, 15000)
        self.assertEqual(route.select(times, proposed, "all"), {"r/D": "buf_1"})
        slots = {"r/D": (0, 0), "s/D": (50000, 0)}
        with self.assertRaises(ValueError):
            p.assign(slots, {"r/D": (25000, 0)}, slots, 3, close=["r/D"])
        with self.assertRaises(ValueError):
            p.assign(slots, {"r/D": (0, 0)}, slots, 3, close=["s/D"])

    def test_bounded_auction(self):
        import timing_placement as p
        slots = {"r1/D": (100, 0), "r2/D": (50000, 0), "r3/D": (90000, 0)}
        choices, moves = p.assign(slots, {"r1/D": slots["r1/D"], "r3/D": slots["r3/D"]}, slots, 3)
        self.assertEqual(choices, {"r1/D": "r1/D", "r3/D": "r3/D"})
        self.assertEqual(moves, {"r1/D": "r2/D", "r3/D": "r2/D"})
        with self.assertRaises(ValueError):
            p.assign(slots, slots, slots, 2)
        with self.assertRaises(ValueError):
            p.assign(slots, {"a/D": (1234567, 0)}, slots, 3)
        with self.assertRaises(ValueError):
            p.assign(slots, slots, slots, 8)

    def test_passive_slots(self):
        from timing_route_worker import passive_slots
        s = Sites({"a": (0, 0, 11 * SITE, "R0")}, [(3 * SITE, 0, 4 * SITE, HEIGHT)])
        self.assertEqual(list(passive_slots(s).values()), [(SITE * 4, 0, "R0")])

    def test_sliding_conserves_every_site(self):
        from itertools import product
        from timing_slide import pockets
        for widths in product(range(4), repeat=4):
            cells, sites, offset = {}, {}, 0
            for index, size in enumerate(widths):
                for _ in range(size):
                    sites[offset, 0] = (str(offset), "R0")
                    offset += SITE
                if index < 3:
                    cells[str(index)] = (offset, 0, SITE * 5)
                    offset += SITE * 5
            before = {x for x, _ in sites}
            after = before.copy()
            plans = pockets(cells, sites, 3)
            seen = set()
            for plan in plans.values():
                self.assertTrue(set(plan["gaps"]) <= after)
                after.difference_update(plan["gaps"])
                x = plan["slot"][0]
                for name, orig, new, _, width in plan["moves"]:
                    self.assertNotIn(name, seen)
                    self.assertLessEqual(abs(orig-new), 3*SITE)
                    seen.add(name)
                    before.update(range(orig, orig+width, SITE))
                    after.update(range(new, new+width, SITE))
                after.update(plan["remaining"])
                after.update(range(x, x+4*SITE, SITE))
            self.assertEqual(after, before)

    def test_adjacent_sites_and_split(self):
        f = {"a": (0, 0, SITE * 3, "R0"), "b": (SITE * 3, 0, SITE * 2, "R0")}
        s = Sites(f, [])
        self.assertEqual(s.take((SITE * 3, HEIGHT // 2), SITE * 2), (SITE * 2, 0, "R0", 0))
        self.assertEqual(s.touched, {"a", "b"})
        self.assertEqual(s.take((SITE * 3, HEIGHT // 2), SITE * 2)[:2], (0, 0))
        with self.assertRaises(ValueError):
            s.take((0, 0), SITE * 2)
        self.assertEqual(len(s.used), 4)

    def test_blockage_hole_and_orientation(self):
        fill = {"f": (0, 0, SITE * 5, "MX")}
        with self.assertRaises(ValueError):
            Sites(fill, [(SITE * 2, 0, SITE * 3, HEIGHT)]).take((0, 0), SITE * 3)
        for origin, orient in [(SITE * 6, "MX"), (SITE * 5, "R0")]:
            with self.assertRaises(ValueError):
                Sites({**fill, "other": (origin, 0, SITE * 3, orient)}, []).take((0, 0), SITE * 6)
        with self.assertRaises(ValueError):
            Sites({**fill, "overlap": (0, 0, SITE, "R0")}, [])

    def test_unimplementable(self):
        for key, kind in [("x", "buf_1"), ("x/D", "none"), ("x/D", "keep"), ("x/D", "inv_1")]:
            with self.assertRaises(ValueError):
                route.select({}, {key: kind}, "all")


class Readback(unittest.TestCase):
    edit = dict(pin="r/D", driver=["src", "Y"], instance="extra", kind="buf_1",
                source="data[4]", branch="delayed")

    def test_feedback_changes_only_unbuffered_observations(self):
        import timing_reserve as reserve
        parent = {"p/D": ("p/Q", 24000, 1400000), "q/D": ("s/Q", 25968, 12073261)}
        child = {"p/D": ("p/Q", 80000, 700000), "q/D": ("s/Q", 24878, 12068384)}
        direct = {"standard-c": parent}
        cases = reserve.collateral(direct, {"c": child}, {"p/D"})
        self.assertEqual(cases["feedback-c"], {"p/D": parent["p/D"], "q/D": child["q/D"]})
        self.assertEqual(reserve.tc.margins(direct | cases, "q/D", 25000), (122, 12043384))
        self.assertEqual(reserve.tc.margins(direct | cases, "p/D", 25000), (1000, 1375000))
        with self.assertRaises(ValueError):
            reserve.collateral(direct, {"c": {"p/D": child["p/D"]}}, {"p/D"})
        with self.assertRaises(ValueError):
            reserve.collateral(direct, {"c": child}, {"missing/D"})

    def test_reserve_rejects_partial_or_unsupported_insertions(self):
        import timing_reserve as reserve
        edits = dict(edits=[self.edit])
        selected = {"r/D": "buf_1", "q/D": "keep"}
        self.assertTrue(reserve.proposal(selected, edits)["routable"])
        for k, v in (("q/D", "none"), ("external", "buf_1"), (reserve.tc.CRC, "buf_1"), ("r/D", "keep")):
            self.assertFalse(reserve.proposal(selected | {k: v}, edits)["routable"])
        for new in (dict(pads=[self.edit]), dict(diodes=[dict(net="delayed")])):
            self.assertFalse(reserve.proposal(selected, edits | new)["routable"])
        with self.assertRaises(ValueError):
            reserve.proposal({"r/D": "unknown"}, edits)

    def test_antenna_report_selects_only_failing_private_pin(self):
        import timing_antenna as ta
        raw = ("Net: data[4]\n  Pin: other/A\n    Layer: Via1\n      Required ratio: 20\n"
               "  Pin: extra/A\n    Layer: Metal3\n      Required ratio: 200 (Cumulative area) (VIOLATED)\n")
        hits = ta.violations(raw, 1)
        self.assertEqual(hits, {"data[4]": [("extra/A", "Metal3")]})
        request = ta.plan(hits, {"edits": [self.edit]})
        self.assertEqual(request, [dict(net="data[4]", pin="extra/A", instance="pw_ant_0")])
        for text in (raw + raw, raw.replace("(VIOLATED)", ""), raw.replace("  Pin: extra/A\n", "Net: y\n")):
            with self.assertRaises(ValueError):
                ta.violations(text, 1)
        for other in ({"delayed": [("r/CLK", "Metal3")]}, {"clk": [("r/D", "Metal3")]}, hits):
            with self.assertRaises(ValueError):
                ta.plan(other, dict(edits=[self.edit], diodes=request))
        diode = dict(request[0], kind="antennanp", distance_nm=1200)
        ta.verify({"diodes": [diode]}, request)
        for change in (dict(pin="r/CLK"), dict(kind="buf_1"), dict(distance_nm=100001)):
            with self.assertRaises(ValueError):
                ta.verify({"diodes": [diode | change]}, request)

    def test_diode_must_share_the_observed_net(self):
        from timing_readback import netlist
        old = "module test; sg13cmos5l_dfrbpq_1 r (.D(data[4]), .CLK(clk)); endmodule"
        add = ("wire delayed; sg13cmos5l_buf_1 extra (.A(data[4]),\n    .X(delayed)); "
               "sg13cmos5l_antennanp pw_ant_0 (.A(data[4])); ")
        new = old.replace(".D(data[4])", ".D(delayed)").replace("endmodule", add + "endmodule")
        diode = dict(net="data[4]", pin="extra/A", instance="pw_ant_0")
        edits = dict(edits=[self.edit], removed=[], refill=[], diodes=[diode])
        netlist(old, new, edits)
        for bad in (new.replace("antennanp", "buf_1"), new.replace("pw_ant_0 (.A(data[4])", "pw_ant_0 (.A(clk)")):
            with self.assertRaises(ValueError):
                netlist(old, bad, edits)

    def test_shared_reset(self):
        from timing_readback import resets, netlist
        from timing_measure import reset_loads
        move = dict(pin="r/D", tie="hi", removed="n", donor="q/D", kept="other", net="m")
        nets = {"n": b" - n ( r RESET_B ) ( hi L_HI ) + USE SIGNAL",
                "m": b" - m ( q RESET_B ) ( other L_HI ) + USE SIGNAL"}
        self.assertEqual(resets(nets, [move], 1),
                         ({"n"}, {"m": {("r", "RESET_B"), ("q", "RESET_B"), ("other", "L_HI")}}))
        for bad, cap in [([move], 0), ([move, move], 2), ([dict(move, donor="r/D")], 1),
                         ([dict(move, kept="hi")], 1), ([dict(move, tie="other")], 1)]:
            with self.assertRaises(ValueError):
                resets(nets, bad, cap)
        old = ("module test; wire m; sg13cmos5l_tiehi other (.L_HI(m)); sg13cmos5l_dfrbpq_1 r (.RESET_B(n)); "
               "wire n; sg13cmos5l_tiehi hi (.L_HI(n)); endmodule")
        new = old.replace("wire n; sg13cmos5l_tiehi hi (.L_HI(n)); ", "").replace("RESET_B(n)", "RESET_B(m)")
        changes = dict(edits=[], moves=[move], removed=[], refill=[])
        netlist(old, new, changes)
        for a, b in [("RESET_B(m)", "RESET_B(n)"), ("tiehi", "tielo"), ("wire m", "wire n")]:
            with self.assertRaises(ValueError):
                netlist(old, new.replace(a, b), changes)
        self.assertEqual(reset_loads({b"m": 0.29}, [move])["above_default_pf"], ["m"])
        self.assertEqual(reset_loads({b"m": 0.28}, [move])["above_default_pf"], [])

    def test_exact_leaf(self):
        from timing_readback import splits

        old = {"data[4]": b" - data[4] ( src Y ) ( r D ) + USE SIGNAL"}
        self.assertEqual(splits(old, [self.edit]), {"data[4]": {("src", "Y"), ("extra", "A")},
                                                    "delayed": {("extra", "X"), ("r", "D")}})
        for e in (dict(pin="r/CLK"), dict(branch="data[4]"), dict(kind="inv_1"), dict(driver=["src", "X"])):
            with self.assertRaises(ValueError):
                splits(old, [self.edit | e])
        with self.assertRaises(ValueError):
            splits(old, [self.edit, self.edit])

    def test_second_buffer_can_only_cut_the_last_private_branch(self):
        from timing_readback import netlist, splits
        old = {"data[4]": b" - data[4] ( src Y ) ( r D ) + USE SIGNAL"}
        pad = dict(self.edit, driver=["extra", "X"], instance="stage", source="delayed", branch="again")
        expected = splits(old, [self.edit], [pad])
        self.assertEqual(expected["delayed"], {("extra", "X"), ("stage", "A")})
        self.assertEqual(expected["again"], {("stage", "X"), ("r", "D")})
        for change in (dict(source="data[4]"), dict(pin="q/D"), dict(driver=["src", "Y"]), dict(branch="delayed")):
            with self.assertRaises(ValueError):
                splits(old, [self.edit], [pad | change])
        rtl = "module t; sg13cmos5l_dfrbpq_1 r (.D(data[4])); endmodule"
        gates = ("module t; wire delayed; wire again; sg13cmos5l_dfrbpq_1 r (.D(again)); "
                 "sg13cmos5l_buf_1 extra (.A(data[4]),\n    .X(delayed)); "
                 "sg13cmos5l_buf_1 stage (.A(delayed),\n    .X(again)); endmodule")
        edits = dict(edits=[self.edit], pads=[pad], removed=[], refill=[])
        netlist(rtl, gates, edits)
        with self.assertRaises(ValueError):
            netlist(rtl, gates.replace(".A(delayed)", ".A(data[4])"), edits)

    def test_noninverting_only(self):
        from timing_readback import netlist

        old = "module test; sg13cmos5l_dfrbpq_1 r (.D(data[4]), .CLK(clk)); endmodule"
        add = "wire delayed; sg13cmos5l_buf_1 extra (.A(data[4]),\n    .X(delayed)); "
        new = old.replace(".D(data[4])", ".D(delayed)").replace("endmodule", add + "endmodule")
        edits = dict(edits=[self.edit], removed=[], refill=[])
        netlist(old, new, edits)
        for a, b in (("data[4]", "data[3]"), ("buf_1", "inv_1"), ("CLK(clk)", "CLK(rst)"),
                     (".D(delayed)", ".D(data[4])"), ("X(delayed)", "X(floating)")):
            with self.assertRaises(ValueError):
                netlist(old, new.replace(a, b), edits)

    def test_distinguish_failed_bound_new_failure_and_repaired(self):
        from timing_measure import changes

        before = {"1": {"x": ("a", -1000, 800000), "y": ("b", 1, 5000)}}
        after = {"1": {"x": ("d", 12000, 400000), "y": ("b", -1, 5000)}}
        delta = changes(before, after, {"x": "buf_1"}, 5000)
        self.assertEqual(delta["repaired"], ["x"])
        self.assertEqual(delta["newly_negative"], ["y"])
        self.assertEqual(delta["outside_assumptions"], ["x"])
        self.assertEqual(delta["edited_missing_guard"], [])
