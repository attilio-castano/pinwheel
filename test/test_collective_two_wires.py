"""Contracts for the board that can run either of two installed programs."""
from collections import Counter
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from streaming_transport import Opcode, command
from collective import demo_board, two_pins as pins, two_wires as w


class Wires(unittest.TestCase):
    def test_design(self):
        designs = list(w.layouts())
        self.assertEqual(len(designs), 4480)
        fits = Counter(b.a for b in designs if not b.missing())
        self.assertEqual((len(fits), fits.total()), (15, 60))
        for b in designs:
            self.assertEqual(fits[b.a], 4 if (b.a >> 4 & 3) in (0, 3) else 0)
        self.assertEqual(pins.NORMAL.missing(), [])
        self.assertEqual(pins.BROKEN.missing(), [(3, 5)])
        self.assertEqual([b.b_first for b in designs if b.a == 7 and not b.missing()], [96, 97, 112, 113])

    def test_calendar(self):
        primary, other = w.install(), w.install(board=pins.BROKEN)
        job, cost = primary.job, primary.job.budget()
        self.assertEqual((cost["edges"], cost["wall"], cost["service"]), (210357, 30051, 78586))
        self.assertEqual((cost["words"], cost["commands"]), (153, 320))
        self.assertEqual(cost["frames"],
                         dict(WRITE=153, COMMIT=21, START=42, EXCHANGE0=62, RELEASE=42))
        self.assertNotEqual(other.job.wires, job.wires)
        self.assertEqual(list(primary.stimulus()), list(other.stimulus()))
        self.assertEqual(primary.fault_from, job.phases[3].launch)
        self.assertEqual(primary.action[:986].count(1), 1)
        self.assertEqual(primary.action[96], 1)
        self.assertEqual(w.TABLE.exposed(), list(range(8, 64, 8)))
        self.assertEqual(w.TABLE.fastest().pitch, 29)

    def test_installed_programs(self):
        for x in (0, 8, 63):
            job = w.install(x).job
            loads = demo_board.loads(job)
            self.assertEqual(len(loads), 6)
            for i, (phase, cards) in enumerate(zip(job.phases, loads, strict=True)):
                op = phase.program
                images = op.images() if i < 2 else (w.BALLOT,) * 7
                counts = ([x >> j & 1 for j in range(6)]+[1] if i < 2 else
                          [1 if op.vote(j) else 2 for j in range(7)])
                self.assertEqual(cards, [[0, 0, n, *im.words]
                                         for im, n in zip(images, counts, strict=True)])

    def test_warm_upload_observed(self):
        job = w.install().job
        frames = job.plans[0].frames
        before = demo_board.loads(job)
        i = next(i for i, (_, r, _) in enumerate(frames) if r.opcode == Opcode.WRITE)
        t, r, size = frames[i]
        word = before[1][0][3] ^ 1
        frames[i] = (t, command(r.sequence, Opcode.WRITE, address=0, word=word), size)
        before[1][0][3] = word
        self.assertEqual(demo_board.loads(job), before)
        frames[i] = (t, command(r.sequence, Opcode.WRITE, address=1, word=word), size)
        with self.assertRaisesRegex(RuntimeError, "address"):
            demo_board.loads(job)
        frames[i] = (t, r, size)
        t, r, size = frames[0]
        frames[0] = (t, command(r.sequence, Opcode.START, expected_generation=2), size)
        with self.assertRaisesRegex(RuntimeError, "installed image"):
            demo_board.loads(job)

    def test_independence(self):
        def fixed(p):
            return [(t, r if r.opcode != Opcode.START else r.sequence, k) for t, r, k in p.frames]
        base = w.install(0)
        for x in range(64):
            run = w.install(x)
            self.assertEqual((run.action, run.job.images, run.job.wires),
                             (base.action, base.job.images, base.job.wires))
            for i, (p, ref) in enumerate(zip(run.job.plans, base.job.plans, strict=True)):
                self.assertEqual(fixed(p), fixed(ref))
                if not (x >> i & 1):
                    self.assertEqual(p.frames, ref.frames)
            _, _, honest, pulse, low, high = w.examples(x)
            self.assertEqual(honest.check(), w.TABLE[x])
            self.assertEqual(pulse.check(), w.TABLE[x | 1])
            self.assertFalse(low.check())
            self.assertTrue(high.check())


if __name__ == "__main__":
    unittest.main()
