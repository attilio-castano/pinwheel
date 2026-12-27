"""Private D choices preserve the intact networks and use the actual pin geometry."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_readback as tr
import timing_route_worker as worker
import timing_shield as sh


class Shield(unittest.TestCase):
    def test_debit_each_threshold_before_intersection(self):
        def group(h, s):
            return {"one": {"q/D": ("r/Q", h, s)}}

        data = {"mixed": group(-20000, 401000), "five": group(28000, 325000), "six": group(0, 999999)}
        table = sh.debit(data, sh.TARGETS)
        self.assertEqual(sh.tc.margins(table, "q/D", 0), (21000, 300000))
        self.assertEqual(sh.tc.verify_choices("q/D\t21000\t300000\tbuf_local", table, sh.tm.SHIELD, 0),
                         {"q/D": "buf_local"})
        worse = sh.debit(dict(data, five=group(28000, 324999)), sh.TARGETS)
        self.assertEqual(sh.tc.verify_choices("q/D\t21000\t299999\tnone", worse, sh.tm.SHIELD, 0),
                         {"q/D": "none"})
        with self.assertRaises(ValueError):
            sh.debit(data, dict(sh.TARGETS, mixed=-1))

    def test_admit_crc_reject_unavailable_or_protected_choices(self):
        crc = sh.tc.CRC
        edits = dict(edits=[dict(pin="q/D", branch="n")], diodes=[dict(net="n")])
        valid = {crc: "dlygate4sd1_1"}
        self.assertEqual(sh.proposed(dict(valid, out="keep"), edits), valid)
        for bad in ({"q/D": "buf_1"}, {"out": "buf_near"}, {"r/D": "none"}, {"out": "keep"}):
            with self.assertRaises(ValueError):
                sh.proposed(bad, edits)
        with self.assertRaises(ValueError):
            sh.proposed(valid, dict(edits, mixed=[1]))

    def test_priority_and_limits(self):
        wanted = {"q/D": "buf_1", "s/D": "buf_close", "t/D": "buf_near", "r/D": "buf_local"}
        groups = list(worker.shield_order(wanted))
        self.assertEqual(groups, [{pin + "/D": "buf_1"} for pin in "rstq"])
        for kind in ("none", "buf_local_2", "dlygate4sd3_1", "keep"):
            with self.assertRaises(ValueError):
                list(worker.shield_order({"r/D": kind}))
        for kind, limit in worker.LOCAL_LIMITS.items():
            row = dict(kind="buf_1", distance_nm=limit, pin="q/D")
            plan = {"q/D": kind}
            tr.check_mixed(dict(mixed=[row]), plan)
            for wrong in ([], [row, row], [dict(row, distance_nm=limit + 1)],
                          [dict(row, kind="dlygate4sd1_1")], [dict(row, pin="r/D")]):
                with self.assertRaises(ValueError):
                    tr.check_mixed(dict(mixed=wrong), plan)

    def test_distance_floors_after_mirroring(self):
        # Cell centre (960,1890). Normal pin x=427.5, mirrored x=12532.5.
        row = dict(kind="buf_1", x=0, y=0)
        for orient, dx in (("N", 427), ("FS", 427), ("FN", 12532), ("S", 12532)):
            reg = b"sg13cmos5l_dfrbpq_1", f"+ PLACED ( 0 0 ) {orient} ;".encode()
            self.assertEqual(tr.distance(row, reg), abs(dx - 960) + 410)
        with self.assertRaises(ValueError):
            tr.distance(row, (b"sg13cmos5l_buf_1", reg[1]))


if __name__ == "__main__":
    unittest.main()
