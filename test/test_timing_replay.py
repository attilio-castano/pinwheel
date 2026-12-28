"""The loaded timer controls have narrower assumptions than the mixed graphs."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_replay as r


class Replay(unittest.TestCase):
    def test_loaded_times_against_each_channel_and_location(self):
        samples = r.slots.benchmark()
        for name in r.RUNS:
            loaded = r.gate.benchmark(name)[0]
            for pct in (5, 6):
                args = r.measured(samples, loaded, pct)
                for same in (True, False):
                    h, s, lo, hi = r.region.limits(samples, same, *args)
                    eligible = [slot for slot in samples if not same or slot[0] == r.slots.SELECTED[0]]
                    late = max(pair[i] for loc in eligible for pair in samples[loc].values() for i in (1, 3))
                    cases = [(k, v) for k, v in loaded.items() if k[0] == pct]
                    def earliest(corner, holds):
                        pvt = corner.split("-", 1)[1]
                        return min(value + samples[loc][pvt, pin][i] - samples[r.slots.SELECTED][pvt, pin][0]
                                   for pin, value in holds.items() for loc in eligible for i in (0, 2))
                    self.assertEqual(h, (250000 + min(a for _, (a, _, _) in cases)) * r.tg.FS)
                    self.assertEqual(s, (19750000 - min(b for _, (_, b, _) in cases)) * r.tg.FS)
                    self.assertEqual(lo, (-250000 - min(earliest(k[2], v[2]) for k, v in cases)) * r.tg.FS)
                    self.assertEqual(hi, (4000000 - late) * r.tg.FS)
            with self.assertRaises(ValueError):
                r.measured(samples, dict(list(loaded.items())[1:]), 5)
            with self.assertRaises(ValueError):
                r.measured(samples, loaded, 4)

    def test_challenges_hit_both_sides_of_the_integer_picosecond_boundary(self):
        for low in (98000, 98001, 98635, 99000):
            bounds = {(5, "all"): (27200, 220000, low, 2297450)}
            checks = r.challenges(bounds)
            self.assertEqual(len(checks), 7)
            first = (low + 999) // 1000
            for offset in (first - 1, first):
                key = 5, "all", offset
                hold = offset * 1000 - low
                result = dict(cases=72, endpoints=6051, hold_fs=hold, setup_fs=220000,
                              failing_hold_endpoints=int(hold < 0), failing_setup_endpoints=0)
                self.assertEqual(r.confirm(bounds, key, checks[key], result)["negative_control"], hold < 0)
                for changes in ({"cases": 71}, {"endpoints": 6050}, {"hold_fs": hold + 6},
                                {"setup_fs": 219990}, {"failing_setup_endpoints": 1},
                                {"failing_hold_endpoints": int(hold >= 0)}):
                    with self.assertRaises(ValueError):
                        r.confirm(bounds, key, checks[key], result | changes)

    def test_fixed_launch_plan_exposes_a_negative_and_a_positive_below_reserve(self):
        tests = r.pin_cases("guard")
        with self.assertRaises(ValueError):
            r.pin_cases("skew")
        self.assertEqual({k: (c["predicted_fs"], c["winner"]) for k, c in tests.items()}, {
            "pins5-split": (25134, "ui_in[7]"), "pins6-split": (1298, "ui_in[2]"),
            "pins5-rst": (-44849, "ui_in[2]"), "pins5-trim": (24134, "ui_in[7]")})
        for key, case in tests.items():
            measured = dict(hold_fs=case["predicted_fs"], setup_fs=case["setup_fs"], cases=72, endpoints=6051,
                            failing_hold_endpoints=2 if key == "pins5-rst" else 0, failing_setup_endpoints=0)
            self.assertEqual(r.pin_result(case, measured)["negative_control"], not key.endswith("split"))
            for bad in ({"cases": 71}, {"endpoints": 6050}, {"hold_fs": measured["hold_fs"] - 6},
                        {"setup_fs": 0}, {"failing_hold_endpoints": int(not measured["failing_hold_endpoints"])}):
                with self.assertRaises(ValueError):
                    r.pin_result(case, measured | bad)
        at_limit = dict(hold_fs=25000, setup_fs=209550, cases=72, endpoints=6051,
                        failing_hold_endpoints=0, failing_setup_endpoints=0)
        with self.assertRaises(ValueError):
            r.pin_result(tests["pins5-trim"] | {"predicted_fs": 24999}, at_limit)

    def test_no_tolerance_for_sign_or_reserve_errors(self):
        key = 5, "all", 98
        result = dict(cases=72, endpoints=6051, hold_fs=1, setup_fs=100000, failing_hold_endpoints=0,
                      failing_setup_endpoints=0)
        # Early slack −1 fs predicted, +1 fs observed.
        with self.assertRaisesRegex(ValueError, "sign or reserve"):
            r.confirm({key[:2]: (27166, 100000, 98001, 2297450)}, key, 0, result)
        with self.assertRaisesRegex(ValueError, "sign or reserve"):
            r.confirm({key[:2]: (27166, 100000, 73000, 2297450)}, key, 25000, result | {"hold_fs": 24999})
