"""Independent checks of first-date selection, returned choices and completion."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import options as opt, option_pins as pins


class Options(unittest.TestCase):
    def check(self, p, *, witness=False, **delays):
        history = p.history()
        first = next(iter(p.answers()), p.n)
        rx = pins.readers(p)
        wires, nets = pins.layout(p, rx, witness, **delays)
        self.assertEqual(nets, 3*p.k+2)
        end, _, _, last = pins.times(p)
        _, hits, stops, replies = pins.predicted(p, rx, wires, last+32)
        self.assertEqual(hits, list(pins.schedule(p, history)))
        self.assertEqual(replies, tuple(pins.expected(p, rx, witness, history)))
        self.assertEqual(stops[len(rx)+3*p.k:len(rx)+3*p.k+p.copies],
                         [end+13+4*first]*p.copies)
        # All guards have the same credit limit. The two groups clear out of phase.
        for i, times in enumerate(hits):
            self.assertEqual(len(times), p.n+1)
            returning = 2*p.k <= i < 3*p.k
            paid = sum(t < end+4 for t in times)
            self.assertEqual(stops[len(rx)+i], end+(11 if returning else 13)+4*(p.n-paid))
        got = tuple(pins.decode(p.n, p.k, p.owners, rx, witness, replies, stops))
        self.assertEqual(len(got), p.owners)
        self.assertEqual(len(set(got)), 1)
        j, answer = got[0]
        self.assertEqual(first, j)
        if witness and j < p.n:
            self.assertTrue(p.check(j, answer))
            # Prefer one exactly when everyone requires it and offers it.
            self.assertEqual(answer, "".join("1" if all(x in {2, 3} for x in col) else "0"
                                             for col in p.cells(j)))
        else:
            self.assertIsNone(answer)

    def test_wire(self):
        self.assertEqual(opt.send(((-1,), (0,), (1,), (2,), (3,))),
                         ("000111011100", "000110"))

    def test_all_cells(self):
        for pair in product(range(-1, 4), repeat=2):
            p = opt.singleton(*pair)
            yes = -1 in pair or bool(pair[0] & pair[1])
            self.assertEqual(bool(p.answers()), yes)
            self.check(p)
            self.check(p, witness=True)
            self.check(p, skew=1)

    def test_histories(self):
        for states in product(((-1, 0), (1, 2), (2, 2)), repeat=4):
            p = opt.Program(tuple(tuple((mask,) for mask in owner)
                                  for owner in zip(*states, strict=True)))
            self.check(p)
            self.check(p, witness=True)

    def test_populations(self):
        rng = Random(726)
        for k, n, owners in product((1, 3, 8), (1, 5, 37), (1, 2, 4)):
            p = opt.Program(tuple(tuple(tuple(rng.randrange(-1, 4) for _ in range(k))
                                        for _ in range(n)) for _ in range(owners)))
            self.check(p)
            self.check(p, witness=True)

    def test_delay(self):
        p = opt.singleton(1, 1)
        rx = pins.readers(p)
        wires, _ = pins.layout(p, rx, False, lag=1)
        _, _, stops, replies = pins.predicted(p, rx, wires, 700)
        self.assertEqual(p.answers(), (0,))
        self.assertEqual(tuple(pins.decode(1, 1, 2, rx, False, replies, stops)), ((1, None),)*2)

    def test_campaign(self):
        self.assertEqual(opt.example().answers(), ())
        self.assertEqual(opt.example(win=True).answers(), (347,))
        p = opt.example(win=True, earlier=True)
        self.assertEqual(p.answers(), (19, 347))
        self.assertEqual(len(pins.readers(p)), 32)
        self.assertEqual(len(pins.detectors(p)), 27)
        self.check(p, witness=True)

    def test_reject(self):
        for invalid in ((), ((),), (((),),), (((0,), (1, 2)),), (((4,),),), (((False,),),)):
            with self.assertRaises(RuntimeError):
                opt.Program(invalid)


if __name__ == "__main__":
    unittest.main()
