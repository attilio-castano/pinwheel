import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import duplex, period_search


class PeriodSearch(unittest.TestCase):
    def test_raw_contacts(self):
        for s, f, k, d in product((0, 4, 5, 6, 7), range(4), range(4), range(4)):
            a = duplex.Action(0, 0, d & 1, d >> 1, k)
            actual = a.next_phase(0, s, bool(f & 1), bool(f & 2))
            self.assertEqual(min(actual, 6), period_search.contact(min(s, 6), f, k, d))

    def test_short_periods(self):
        result = period_search.replay()
        self.assertEqual(result["free"],
                         [((1, a), (2, b)) for a, b in product((1, 3), (0, 2))])
        local = [((1, a), (2, 2)) for a in (1, 3)]
        self.assertEqual(result["pairs"], [(code, (1, 2)) for code in local])
        self.assertEqual(result["rhythms"], 316)
        self.assertEqual([roles for roles, _ in result["candidates"]], local)
        for _, surviving in result["candidates"]:
            self.assertEqual(len(surviving), 16)
            self.assertTrue(all(set(w) == set("AB") for w in surviving))
        self.assertEqual(result["full"], [7, 11, 13, 14, 15])
        self.assertEqual(result["searches"], 1758)
        self.assertEqual(result["states"], 314174)
        self.assertEqual(result["transitions"], 2857128)


if __name__ == "__main__":
    unittest.main()
