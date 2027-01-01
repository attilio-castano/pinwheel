import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.agreements import Edge, Offers, path
from collective.duplex import Action, Tape, duel, initialize, parity, rest
from collective.duplex_raw import simulate
from collective.handshake_search import minimum


class Duplex(unittest.TestCase):
    def test_handshake(self):
        for a, b in product((0, 1), (0, 2)):
            t = parity(2, (duel(a, b),))
            r = simulate(t)
            self.assertEqual(r.check(t), int(bool(a and b)))
            turn, blank = t.run()
            self.assertEqual(turn.free, 0 if a and b else 3)
            self.assertEqual(blank.free, 3)
            if a and b:
                self.assertEqual(turn.phase, (6, 4))
                self.assertEqual(r.dates, ((28, 46), (28, 46)))

    def test_renewal(self):
        # Force both classes present. Retain and release them independently.
        for m, n in product(range(4), repeat=2):
            t = parity(2, (duel(1, 2), rest(m), rest(n)))
            simulate(t).check(t)
            slots = tuple(t.run())
            self.assertEqual(slots[1].phase, (7 if m & 2 else 0, 5 if m & 1 else 0))
            self.assertEqual(slots[2].phase, (7 if m & n & 2 else 0, 5 if m & n & 1 else 0))
        # Omitting the first marker exposes a *late* earlier loss to B at 6.
        t = parity(3, (duel(1, 2), rest(3), Action(0, 4, 0, 0, 2)))
        self.assertEqual(tuple(t.run())[2].phase, (7, 6, 0))
        simulate(t).check(t)

    def test_masks(self):
        ticks = 0
        for mask, d, e in product(range(4), repeat=3):
            for first, second in product((0, 1, 2), repeat=2):
                a = int(first == 1)+2*(second == 1)
                b = int(first == 2)+2*(second == 2)
                op = Action(a, b, d, e, mask)
                for pre in (rest(3), duel(1, 2), initialize(2, 1), initialize(2, 2)):
                    t = parity(2, (pre, op, rest(3)))
                    simulate(t).check(t)
                    ticks += 12*t.close
        self.assertLess(ticks, 4_000_000)

    def test_address(self):
        seq = (Action(1, 0, 0, 0), Action(0, 2, 0, 0), Action(1, 2, 0, 0), rest(3))
        for choices in product(range(4), repeat=4):
            t = Tape(2, seq, choices, "01100")
            want = sum(bits & m == m for bits, m in zip((1, 2, 3, 0), choices))
            for a, b in product(range(2), repeat=2):
                r = simulate(t, marker_lag=a, table_lag=b)
                self.assertEqual(r.check(t, marker_lag=a), want)

    def test_private_receipts(self):
        ticks = 0
        for ready in product((False, True), repeat=6):
            edges = tuple(Edge(i, (i+1) % 3, ready[2*i], ready[2*i+1]) for i in range(3))
            for mask in range(8):
                game = Offers(3, edges, mask)
                t = game.tape()
                chosen, receipts = game.check(t, simulate(t))
                expected = [i+1 for i, e in enumerate(edges) if e.left and e.right
                            and mask >> e.i & 1 and mask >> e.j & 1]
                self.assertEqual(list(chosen), expected[:1])
                self.assertEqual(receipts.count(0), 3-mask.bit_count())
                ticks += 15*t.close
        for j in range(2):
            game = path(64, j)
            t = game.tape()
            self.assertEqual(len(game.check(t, simulate(t))[0]), 31+j)
            ticks += 198*t.close
        self.assertLess(ticks, 3_000_000)

    def test_one_vote(self):
        for skip in (False, True):
            r = minimum(0, omit_empty=skip)
            self.assertEqual(r["goals"], {"discard": None, "spent": None, "return": None})

    def test_invalid(self):
        with self.assertRaises(RuntimeError):
            duel(1, 1)
        with self.assertRaises(RuntimeError):
            rest(4)
        with self.assertRaises(RuntimeError):
            initialize(2, 4)
        for c, x in (((rest(3),), (4,)), ((duel(0, 4),), (1,)), ((), (0,))):
            with self.assertRaises(RuntimeError):
                Tape(2, c, x, "01")


if __name__ == "__main__":
    unittest.main()
