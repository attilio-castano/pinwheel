import sys
import unittest
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import timed_formulas as tf, timed_pins as tp, timed_search as search


class TimedCompiler(unittest.TestCase):
    def test_early_and_late_shortcut(self):
        pair = tf.both(0, 1)
        first = tf.menu(2, pair)
        second = tf.menu(pair, 2)
        self.assertEqual((first.limit, second.limit), (3, 3))
        self.assertEqual((len(first.groups), len(second.groups)), (1, 2))
        for word in range(8):
            self.assertEqual(first.score(word), tf.winner((2, pair), word))
            self.assertEqual(second.score(word), tf.winner((pair, 2), word))
        joined = tf.Plan((second.sends,), second.limit, second.width)
        self.assertEqual(joined.score(6), 2)
        self.assertEqual(second.score(6), 1)

    def test_stretch(self):
        expr = tf.both(tf.either(0, tf.both(1, 2)), tf.either(tf.both(3, 4), tf.both(5, 6)))
        lo, base, hi = 3, 8, 42
        width = tf.price(expr).width
        plan = tf.Plan(tf.emit(expr, lo, base, hi), hi, hi-1)
        for word in range(128):
            for start in range(lo, base+1):
                end = plan.trace(word, start)[-1]
                if tf.truth(expr, word):
                    self.assertEqual(end, hi)
                else:
                    self.assertLessEqual(end, base+width)
            for start in (lo-1, hi, hi+1):
                self.assertEqual(plan.trace(word, start)[-1], start)

    def test_prices(self):
        rules, late, early = tp.panel(8, 4, 4)
        schedule = tf.menu(*rules)
        self.assertEqual(schedule.score(late), 1)
        self.assertEqual(schedule.score(early), 8)
        self.assertEqual((schedule.limit, len(schedule.groups)), (32, 8))
        f = tf.either(*rules)
        self.assertEqual(tf.price(f), tf.Price(24, 8, 4**8, 32*4**8))
        self.assertEqual(tf.price(tf.dual(f)).clauses, 8*4**4)
        self.assertEqual(tf.labels(f), tuple(range(128)))
        repeated = tf.both(0, tf.either(0, 1))
        self.assertEqual(len(tf.menu(repeated).sends), 3)
        for word in range(4):
            self.assertEqual(tf.menu(repeated).score(word), word & 1)

    def test_all_decoders(self):
        for n in range(1, 5):
            result = search.trial(n)
            self.assertGreater(result["matches"], 0)
            self.assertGreaterEqual(result["circuits"], result["useful"])

    def test_reject(self):
        for args in ((), (-1,), (("?", 0, 1),), (True,)):
            with self.assertRaises(RuntimeError):
                tf.menu(*args)
        with self.assertRaises(RuntimeError):
            tf.Plan(((tf.Veto(0, 0, 0),),), 1, 0)
        with self.assertRaises(RuntimeError):
            tp.decode(10, 16)


class TimedPins(unittest.TestCase):
    def test_pulses(self):
        rng = Random(174)
        for n in range(1, 5):
            for rules in search.menus(tuple(range(n))):
                plan = tf.menu(*rules)
                for word in range(1 << n):
                    kind = rng.randrange(1000000)
                    board = tp.Chain(plan, word, kind)
                    _, _, stops, _ = board.predict(board.release)
                    dates, _, score = board.read(stops)
                    self.assertEqual(dates, plan.trace(word))
                    self.assertEqual(score, tf.winner(rules, word))

    def test_lost_date(self):
        plan = tf.menu(tf.either(tf.both(0, 1), tf.both(2, 3)))
        for kind, expected in (("edge", (1, 1)), ("beyond", (1, 3))):
            board = tp.Chain(plan, 9, kind)
            self.assertEqual(board.read(board.predict(board.release)[2])[0], expected)


if __name__ == "__main__":
    unittest.main()
