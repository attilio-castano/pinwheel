"""Clock-leaf offsets and data-path improvements on the two opposed paths."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_phase as phase


class Opposing(unittest.TestCase):
    def test_common_clock_cancels_and_launch_is_fixed(self):
        lines = [f"graph\t4\t6\t{20*phase.tg.NS}\t{250*phase.tb.PS}",
                 "c\t0\t1\t20\t999", "c\t1\t2\t2\t8", "c\t1\t3\t4\t9",
                 "a\t1\t3\t7\t9", "a\t1\t3\t8\t8", "a\t2\t3\t1\t2",
                 "a\t3\t4\t6\t9", "a\t3\t5\t2\t4"]
        for (q, d, _, _), launch, sink, start, finish in zip(
                phase.PATHS, (1, 2), (4, 5), (2, 3), (3, 2), strict=True):
            lines += [f"l\t{launch}\t{q}\t{start}\t0", f"e\t{sink}\t{d}\t1\t{finish}\t-3\t1"]
        first, second = phase.paths("\n".join(lines))
        self.assertEqual(first[4:], (2, 13, 9, -3, 9 - 250 * phase.tb.PS))
        self.assertEqual(second[4:], (4, 3, 8, -3, 2 - 250 * phase.tb.PS))

    def test_find_opposed_internal_minima_only(self):
        rows = ["internal\tregister\tb/D\t1\t4\ta/Q\t5\ta/Q",
                "internal\tregister\tb/D\t0\t-2\ta/Q\t3\ta/Q",
                "internal\tregister\tc/D\t1\t1\tb/Q\t7\tb/Q",
                "internal\tregister\ta/D\t0\t-99\tc/Q\t2\tc/Q",
                "ena\tregister\tb/D\t0\t-17\tena\t7\tena"]
        found = phase.branches("\n".join(rows), {"a": "x", "b": "y", "c": "x"})
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0][:3], (-1, "x", "y"))

    def test_measured_pair_and_damaged_table(self):
        text = phase.benchmark("drive")
        pairs = phase.parse(text)
        self.assertEqual(pairs["mixed"], (-2941124625, 1873355885))
        self.assertTrue(all(min(pairs[rc]) > 0 for rc in phase.tc.RC))
        for bad in (text + text, text.split("\n", 1)[1], text.replace("_1435_", "_1436_", 1),
                    text.replace("112", "114", 1), text.replace("-2941124625", "-2941124624")):
            with self.assertRaises(ValueError):
                phase.parse(bad)
