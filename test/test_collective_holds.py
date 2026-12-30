"""Universal timing programs, pruning, and the limits of single holds."""
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from collective import holds, hold_search
from collective.booking_maps import Summary, summarize


class Holds(unittest.TestCase):
    def test_all_small_alphabets(self):
        for k in range(2, 5):
            specs = set(hold_search.targets(k))
            for mask in range(1, 1 << k):
                wheel = holds.Wheel(k, tuple(i for i in range(k) if mask >> i & 1))
                hold_search.direct(wheel, specs)

    def test_extremes(self):
        for k in (3, 5, 9, 31, 257):
            self.assertEqual(holds.Wheel(k, (1,)).durations(), (k*k-2*k+2, k*k-3*k+3))
            self.assertEqual(holds.Wheel(k, tuple(range(k))).durations(), (k-1, k-1))
            wheel = holds.Wheel(k, tuple(range(0, k, 2)))
            self.assertEqual(wheel.durations(), (k, k-1))
            row = (1, 1)+(k+1,)*(k-2)
            with self.assertRaises(RuntimeError):
                wheel.build(row, k-1)
            for both, n in enumerate(wheel.durations()):
                program = wheel.build(row, n, both)
                self.assertEqual(len(program.holds), 1)
                emitted = tuple(holds.days(k, program.word()))
                self.assertEqual(program.decode(summarize(emitted).values), row)

    def test_translations(self):
        rng = Random(5809)
        for k in range(2, 21):
            for _ in range(10):
                w = tuple(sorted(rng.sample(range(k), rng.randrange(1, k+1))))
                wheel = holds.Wheel(k, w)
                base = rng.randrange(-10**17, 10**17)
                f = (base,)+tuple(sorted(base+rng.randrange(k+1) for _ in range(k-1)))
                for both, n in enumerate(wheel.durations()):
                    program = wheel.build(f, n+rng.randrange(12), both)
                    row = holds.replay(k, program.word())
                    for j in (-10**18, -1, 0, k-1, k, 10**18):
                        self.assertEqual(program.read(row, j), holds.value(f, j))
                    self.assertLess(len(program.holds), k)
                    self.assertEqual(sum(map(len, program.word())), holds.price(row, program.dates))

    def test_prune(self):
        f = Summary((17, 19, 19, 19, 22))
        word = tuple(holds.vetoes(f.compile()))
        self.assertEqual(sum(map(len, word)), 33)
        minimal = tuple(holds.prune(f.k, iter(word)))
        self.assertEqual(sum(map(len, minimal)), 3)
        self.assertEqual(tuple(holds.prune(f.k, minimal)), minimal)
        self.assertEqual(summarize(tuple(holds.days(f.k, minimal))), f)
        self.assertEqual(holds.representatives(f.values), (0, 3))
        self.assertEqual(holds.price(f.values, 23), 13)

    def test_split(self):
        wheel = holds.Wheel(7, (0, 2, 4, 6))
        row = (2, 3, 5, 5, 6, 7, 7)
        with self.assertRaises(RuntimeError):
            wheel.build(row, 3)
        self.assertEqual(hold_search.split(wheel, 3, row), [[0, 6], [2, 4], [0, 6]])
        self.assertEqual(tuple(Summary(row).compile()), ("0110", "1001", "0110"))

    def test_rejections(self):
        for k, w in ((1, (0,)), (2, ()), (3, (1, 0)), (3, (0, 0)), (3, (3,))):
            with self.assertRaises(RuntimeError):
                holds.Wheel(k, w)
        wheel = holds.Wheel(3, (0, 2))
        for bad in ((1, 0, 1), (1, 2), (0, 2, 4), (1, 1.5, 2)):
            with self.assertRaises(RuntimeError):
                wheel.build(bad, 3)
        with self.assertRaises(RuntimeError):
            tuple(holds.days(5, ((1,),)))


if __name__ == "__main__":
    unittest.main()
