"""Shared private function programs and route recovery."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import arrival, booking, catalan, catalan_search
from collective.booking_maps import summarize
from collective.catalan_pins import fixture, fold


class Frames(unittest.TestCase):
    def test_enumerate(self):
        self.assertEqual(catalan_search.survey(5), dict(k=5, rules=42, frames=6720, pairs=1764,
                                                       short=[0, 1]))

    def test_chain(self):
        rng = Random(2148)
        for k in (3, 5, 7, 9):
            rules = tuple(catalan_search.rules(k))
            for depth, size in product((1, 2, 5), (1, 3, 7)):
                frames = catalan.chain(k, depth)
                self.assertEqual(sum(f.size for f in frames), k*depth-min(2, depth))
                inputs = tuple(tuple(rng.choices(rules, k=depth)) for _ in range(size))
                word = booking.approvals([catalan.encode(frames, row) for row in inputs])
                self.assertEqual(word, catalan.encode(frames, tuple(map(catalan.meet, zip(*inputs)))))
                expected = fold(inputs)
                observed = summarize(word).values
                for i in range(k):
                    self.assertEqual(catalan.answer(frames, observed, i), expected[i])
                    start = (frames[0].base+i) % k
                    _, events = booking.first(word, start)
                    path = catalan.inspect_path(frames, events, start)
                    self.assertEqual((path[0], path[-1]), (i, expected[i]))

    def test_bad_alignment(self):
        # Waiting is possible at the center but neither neighbor. Radius one fails.
        with self.assertRaisesRegex(RuntimeError, "Frame too short"):
            catalan.book_frame(13, -6, 12).emit(tuple(range(13)))
        unit = tuple(range(5))
        with self.assertRaisesRegex(RuntimeError, "alignment"):
            catalan.encode(catalan.chain(5, 1)*2, (unit, unit))
        with self.assertRaises(RuntimeError):
            catalan.book_frame(5, 0, 4).emit((0, 0, 2, 1, 4))


class Timetables(unittest.TestCase):
    def test_missed_offer(self):
        q = arrival.Route(5, 4, 2)
        self.assertEqual(arrival.profile(5, ((0, 3), (1, 2), (2, 3))), (2, 2, 3, 4, 4))
        profiles = ((1, 1, 3, 3, 4), (0, 2, 3, 4, 4))
        self.assertEqual(q.matching(profiles, (0, 1, 2)), (0, 1))
        with self.assertRaisesRegex(RuntimeError, "better local"):
            q.matching(profiles, (0, 2, 3))
        with self.assertRaises(RuntimeError):
            arrival.Route(5, 2, 1).send(((3, 3, 3, 4, 4),))

    def test_switch(self):
        for cancel in (-1, 1):
            data = fixture(8, 8, cancel)
            self.assertEqual(set(arrival.earliest(11, [row])[-1] for row in data), {10})
            self.assertEqual(arrival.earliest(11, data)[-1], 8+int(cancel >= 0))

    def test_arbitrary_offers(self):
        rng = Random(65537)
        for h in range(2, 11):
            for bound in (1, h//2, h-1):
                legs, r = 4, 3
                q = arrival.Route(h, bound, legs)

                def random_leg():
                    # Add a fallback wherever no service would exceed the bound.
                    out = [(t, t+bound) for t in range(h-1-bound)]
                    out += [(t, rng.randrange(t, h-1)) for t in rng.choices(range(h-1), k=3)]
                    return tuple(out)
                tables = tuple(tuple(random_leg() for _ in range(legs)) for _ in range(r))
                profiles = [tuple(arrival.profile(h, leg) for leg in row) for row in tables]
                days = booking.approvals([q.send(p) for p in profiles])
                for i in range(h):
                    expected = arrival.earliest(h, tables, i)
                    finish, actions = booking.first(days, i)
                    self.assertEqual(q.decode(finish), expected[-1])
                    self.assertEqual(catalan.inspect_path(q.frames, actions, i, shift=bound), expected)


if __name__ == "__main__":
    unittest.main()
