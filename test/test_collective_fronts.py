"""Width-time trade and lossless deadline projection for successful paths."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import arrival, booking, catalan_pins, front_search, fronts, holds


class Fronts(unittest.TestCase):
    def test_reachable(self):
        self.assertEqual(front_search.survey(4),
                         dict(k=4, trials=360, rejected=168, replayed=800, pairs=4416))

    def test_gap(self):
        wheel = holds.Wheel(5, (0, 2, 4))
        with self.assertRaisesRegex(RuntimeError, "forced"):
            fronts.Frame(wheel, 5, 2, 0)
        with self.assertRaisesRegex(RuntimeError, "arrival"):
            fronts.Frame(wheel, 4, 2, 0).emit((3, 3, 3, 3))
        with self.assertRaisesRegex(RuntimeError, "minimum"):
            fronts.Route(6, (2, 1), 2, 5).normalize(0, (1, 2, 3, 4, 5, 5))

    def test_translations(self):
        rng = Random(8801)
        for k in (3, 5, 8, 14, 23):
            for h in range(2, k):
                for length in (1, h-1):
                    wheel = holds.Wheel(k, tuple(sorted(rng.sample(range(k), min(4, k)))))
                    b = rng.randrange(-100, 20)
                    f = sorted(rng.randint(i, min(h-1, i+length)) for i in range(h))
                    frame = fronts.Frame(wheel, h, length, b)
                    front_search.replay(frame, tuple(f))
                    self.assertEqual(frame.emit(tuple(f)),
                                     fronts.Frame(wheel, h, length, b+k).emit(tuple(f)))

    def test_choices(self):
        self.assertEqual(min(fronts.compare(11, 10, 8)), (1674, 17, 186))
        self.assertEqual(min(fronts.compare(3, 2, 8)), (87, 5, 29))
        for scale in (2, 3, 4, 5, 7, 8, 16):
            data = list(fronts.compare(3, 2, 8, scale))
            booking.Plan((data[-1][1]+1)//2, scale)
            with self.assertRaisesRegex(RuntimeError, "duration"):
                booking.Plan((data[-1][1]+3)//2, scale)

    def test_compose(self):
        tables = catalan_pins.fixture(8, 8, 1)
        q = fronts.Route(11, (1,)*8, 2, 5)
        private = [q.send(tuple(arrival.profile(11, x) for x in row)) for row in tables]
        end, selected = booking.first(booking.approvals(private))
        self.assertEqual(q.read(selected), (0, 1, 3, 4, 5, 6, 7, 8, 9))
        self.assertEqual(q.decode(end), 9)
        with self.assertRaisesRegex(RuntimeError, "count"):
            q.read(selected[:-1])

    def test_heterogeneous(self):
        rng = Random(4433)
        for extra, legs, size in product(range(2, 10), (1, 3, 8), (1, 3, 6)):
            floors = tuple(rng.randrange(4) for _ in range(legs))
            h = sum(floors)+extra
            q = fronts.Route(h, floors, extra-1, (extra+1) | 1)

            def offers(minimum):
                out = []
                for i in range(h-1-minimum):
                    if rng.randrange(2):
                        out.append((i, rng.randrange(i+minimum, h-1)))
                return tuple(out)

            tables = [tuple(offers(f) for f in floors) for _ in range(size)]
            rows = [q.send(tuple(arrival.profile(h, x) for x in r)) for r in tables]
            for i in range(q.h):
                end, selected = booking.first(booking.approvals(rows), i)
                ref = arrival.earliest(h, tables, i)
                self.assertEqual(q.read(selected, i), tuple(q.project(j, t) for j, t in enumerate(ref)))
                self.assertEqual(q.decode(end), ref[-1])


if __name__ == "__main__":
    unittest.main()
