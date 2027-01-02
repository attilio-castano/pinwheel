import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.switch_raw import Profile, simulate
from collective.switches import Switch, Tape, rotation


class Switches(unittest.TestCase):
    def test_all(self):
        clocks = comparisons = 0
        for n in range(1, 7):
            xs = range(1, n+1)
            for f in product(xs, repeat=n):
                s = Switch.make(f)
                s.check()
                comparisons += 2*n*len(s.word)
                if n <= 5:
                    for x, yes, width in product(xs, (True, False), (2, 4)):
                        job = Tape(x, ((s, (False, yes)),))
                        result = simulate(job, width, int(width == 4))
                        clocks += len(result.inputs)
        self.assertLess(clocks, 32_000_000)
        self.assertLess(comparisons, 10_000_000)

    def test_compose(self):
        shifts = (3, 2, 6, 4)
        programs = tuple(Switch.make(rotation(7, i)) for i in shifts)
        for replies in product(((False, False), (True, False), (True, True)), repeat=4):
            for x in (1, 5, 7):
                tape = Tape(x, tuple(zip(programs, replies, strict=True)))
                raw = simulate(tape, 4)
                self.assertEqual(simulate(tape, 4, 1).hits, raw.hits)
                total = sum(i for i, team in zip(shifts, replies, strict=True) if any(team))
                self.assertEqual(tape.answer[0], 1+(x-1+total) % 7)

    def test_feedback(self):
        action = Switch.make((1, 1, 3))
        tape = Tape(2, ((action, (True,)),))
        a = simulate(tape, 2)
        b = simulate(tape, 2, 1, wrong=True)
        p = Profile(2, 4)
        self.assertEqual((p.read(a.stop, 24), p.read(b.stop, 24)), ((1, 1), (3, 0)))

    def test_initial_low(self):
        tape = Tape(2, ((Switch.make((1, 1, 3)), (True,)),))
        self.assertEqual(simulate(tape, 4, 1).hits, (8, 36, 52, 68))
        self.assertEqual(simulate(tape, 4, 1, late=True, wrong=True).hits, (0, 16, 32, 48))

    def test_byte(self):
        p = Profile(2, 257)
        self.assertEqual((p.low, p.high), (256, 256))
        for f in (rotation(256, 1), rotation(256, -1), rotation(256, 128),
                  (19,)*256, tuple(range(256, 0, -1))):
            s = Switch.make(f)
            s.check()
            for x in (1, 127, 128, 256):
                for yes in (False, True):
                    simulate(Tape(x, ((s, (yes,)),)), 2)

    def test_bad(self):
        for f in ((), (1, 0), (1, True), (3, 2)):
            with self.assertRaises(RuntimeError):
                Switch.make(f)
        for width, k in ((2, 258), (4, 129), (1, 5)):
            with self.assertRaises(RuntimeError):
                Profile(width, k)
