import sys
import unittest
from dataclasses import replace
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import team_pins as tp


class TeamPins(unittest.TestCase):
    def check_run(self, board, fault=None):
        pins, events, stops, _ = board.predict(board.release)
        expected, rows = board.verify(pins, events, stops, fault)
        count, first, _, _ = board.read(stops)
        self.assertEqual(len(events[0]), board.grid.plans+1)
        self.assertEqual(len(events[1]), 1)
        self.assertEqual((count, first),
                         (rows.count(True), (rows+(True,)).index(True)))
        return expected

    def test_all_static_lags(self):
        for g in (tp.Grid(1, 2, 2), tp.Grid(2, 1, 2), tp.Grid(2, 2, 1), tp.Grid(2, 3, 1)):
            for word in range(1 << g.size):
                board = tp.Board(g, word, "early")
                initial = board.wires
                for bits in range(1 << (g.size+3)):
                    board.wires = [
                        tuple(tuple(replace(tap, delay=(bits >> tap.chip) & 1) for tap in net)
                              for net in pair) for pair in initial]
                    self.check_run(board)

    def test_long_recovery(self):
        rng = Random(8485)
        for g in (tp.Grid(10, 24, 2), tp.Grid(3, 42, 1), tp.Grid(21, 1, 1)):
            full = (1 << g.size)-1
            for i in range(14):
                word = (0, full, full ^ (1 << (g.size-1)), rng.getrandbits(g.size))[min(i, 3)]
                board = tp.Board(g, word, rng.randrange(1000000))
                board.program()
                self.check_run(board)

    def test_two_ticks_can_lie_in_both_directions(self):
        g = tp.Grid(2, 3, 1)
        for word, live, lag, bad in ((63, "near", "beyond", (False, True)),
                                     (61, "fill", "hide", (True, True))):
            a, b = tp.Board(g, word, live), tp.Board(g, word, lag)
            self.assertEqual(self.check_run(a), self.check_run(b, bad))
            self.assertEqual([tap.chip for pair in b.wires for net in pair
                              for tap in net if tap.delay > 1], [4])

    def test_limits(self):
        for shape in ((0, 1, 1), (2, 43, 1), (2, 1, True), (tp.MAX_BITS, 2, 1)):
            with self.assertRaises(RuntimeError):
                tp.Grid(*shape)
        board = tp.Board(tp.Grid(4, 3, 1), 1, "early")
        stops = board.predict(board.release)[2]
        for i in (0, 1):
            shifted = stops.copy()
            shifted[i] += 2
            with self.assertRaises(RuntimeError):
                board.read(shifted)


if __name__ == "__main__":
    unittest.main()
