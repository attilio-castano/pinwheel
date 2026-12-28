from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_slots as ts


class Slots(unittest.TestCase):
    def test_half_ps_errors_on_both_paths_and_all_polarities(self):
        clock = [[3, 4, 5, 1, 1, 1]] * 12
        data = [[4, 4, 5, 2, 4, 7]] * 12
        old = ts.tp.arrival([sum(c) for c in zip(*clock)], [sum(c) for c in zip(*data)], 5)
        early, late = ts.bounds(clock, data)
        self.assertEqual((early, late), (min(old["earliest"]), max(old["latest"])))
        zero = [[0] * 6]
        self.assertEqual(ts.bounds(clock + zero, data + zero), (early - 1000, late + 1000))
        with self.assertRaises(ValueError):
            ts.bounds(clock, data + zero)

    def test_reject_missing_location_duplicate_pin_or_mutated_control(self):
        folder = ts.tc.ROOT / "test/fixtures/streaming-8x4-timing"
        rows = (folder / "slots.tsv").read_text().splitlines()
        one = next(i for i, row in enumerate(rows) if row.startswith("1\t17\t"))
        changed = rows.copy()
        changed[one] = changed[one].rsplit("\t", 1)[0] + "\t3999999"
        for bad in (rows[:-1], rows + rows[:1], changed):
            with self.assertRaises(ValueError):
                ts.parse("\n".join(bad))

    def test_same_row_and_whole_archive_have_different_reset_requirements(self):
        slots = ts.benchmark()
        observed = ts.la.parse(ts.la.benchmark("drive"))
        expected = ((True, -18795, 2433500, (1, 16)), (False, 124205, 2297450, (26, 19)))
        for local, lower, upper, limiting in expected:
            envelope = ts.envelope(slots, local)
            values, sources = ts.translate(slots, observed, envelope)
            self.assertEqual(len(values), 162)
            summary = ts.la.limits(values)
            self.assertEqual(ts.input_interval(summary), (lower, upper))
            self.assertEqual(ts.input_interval(summary, 260, 30, 110), (lower + 25000, upper - 10000))
            with self.assertRaises(ValueError):
                ts.input_interval(summary, 250, -1, 0)
            key = tuple(summary["controlling"][0])
            self.assertEqual((key[1], sources[key][0]), ("rst_n", (limiting, "full")))
            for loc, entries in slots.items():
                if not local or loc[0] == ts.SELECTED[0]:
                    for pin, (a, b, x, y) in entries.items():
                        lo, hi = envelope[pin]
                        self.assertLessEqual(lo[0], min(a, x))
                        self.assertGreaterEqual(hi[1], max(b, y))

        key = "stress-" + ts.tc.CORNERS[0], "rst_n"
        h, gap = observed[key]
        for bad in ((h, gap+1), (h+1000000, gap)):
            with self.assertRaises(ValueError):
                ts.translate(slots, {**observed, key: bad}, envelope)


if __name__ == "__main__":
    unittest.main()
