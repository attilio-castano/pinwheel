"""Check the quiet installer, bounded guards and pulse apertures, without Icarus."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import quiet as q, quiet_pins as pins, quiet_trials as trials
from collective.bank import start
from collective.showcase import BOOK


class Repair(unittest.TestCase):
    def test_trials(self):
        rows = {}
        for name, masks, book, lag in trials.cases():
            net = q.install(*masks, book, lag=lag)
            out, _, row = pins.forecast(net, *masks, book)
            trials.check(name, row)
            rows[name] = row["observed"], row["vacancy"], row["sample"], row["answer"]
            price = net.budget()
            self.assertEqual((price["devices"], price["words"], price["commands"]), (22, 91, 159))
            self.assertEqual((price["wall"], price["service"], price["nets"]), (2792, 38961, 10))
            self.assertEqual(len(net.images), len(out))
            self.assertLess(max(r.stop for r in out), q.CLOSE)
            self.assertTrue(all(p.frames[0][0] == 0 and p.frames[1][0] == q.CLOSE for p in net.plans))
        self.assertEqual(rows["before"], ((2, 1), 366, 389, 1))
        self.assertEqual(rows["after"], ((4, 2), 438, 470, 0))
        self.assertEqual(rows["heard"], ((4, 0), 438, 452, 0))
        self.assertEqual(rows["late-blocker"], ((3, 0), 402, 416, 0))
        self.assertEqual(rows["last"], ((6, 3), 510, 549, 1))

    def test_source_windows(self):
        # Each nonempty count in a guarded role polls at most once
        # successfully. Compare the raw hit and pre-edge retirement with
        # the independent interval calculation on the encoded words.
        for name, masks, book, lag in trials.cases():
            net = q.install(*masks, book, lag=lag)
            scripts, _ = q.scripts(masks[2], book)
            actual, _ = pins.evaluate(net)
            for script, plan, row in zip(scripts, net.plans, actual, strict=True):
                timing = script.inspect(start(plan))
                t = row.stop+1-q.ACCEPT
                if row.fault:
                    self.assertEqual(timing.questions[0].first_fault, t)
                    continue
                self.assertEqual(len(timing.questions), len(row.hits))
                for question, hit in zip(timing.questions, row.hits):
                    self.assertLessEqual(question.first.earliest, hit-q.ACCEPT)
                    self.assertLessEqual(hit-q.ACCEPT, question.first.latest)
                self.assertLessEqual(timing.retained.earliest, t)
                self.assertLessEqual(t, timing.retained.latest)

    def test_access(self):
        a, b, c, d = (q.install(*m, book, lag=lag) for _, m, book, lag in list(trials.cases())[:4])
        self.assertEqual(a.images, b.images)
        self.assertEqual(a.wires, b.wires)
        changed = [(i, u[1].logical ^ v[1].logical)
                   for i, (p, r) in enumerate(zip(a.plans, b.plans, strict=True))
                   for u, v in zip(p.frames, r.frames, strict=True) if u != v]
        self.assertEqual(changed, [(2, 1 << 96)])
        for left, right, port in ((b, c, q.ROM), (c, d, q.QUESTION)):
            self.assertEqual([i for i, pair in enumerate(zip(left.images, right.images, strict=True))
                              if pair[0] != pair[1]], [port])

    def test_questions(self):
        for mask in range(16):
            script, count = q.question(mask)
            duty = ~pins.local(script.compile().words, count, (-1, -1)).drive[0]
            for job in range(7):
                for i in range(4):
                    start = q.SAMPLE + q.SLOT*job + q.STEP*i - 2
                    self.assertEqual(duty >> start & 511, 511*(mask >> i & 1))

    def test_columns(self):
        for n in range(128):
            values = tuple(n >> j & 1 for j in range(7))
            image = q.column(values).compile()
            veto = pins.local(image.words, 1, (-1, -1)).drive[0]
            # All four job-pulse ticks, shifted by any two forward
            # delays less the private tap delay. Then a forced release.
            for j, yes in enumerate(values):
                start = q.CHOOSE + q.SLOT*j - 2
                self.assertEqual(veto >> start & 1023, 1023*(1-yes))
            self.assertEqual(veto >> (q.CHOOSE + 7*q.SLOT - 2), 0)

    def test_missing_strobe(self):
        lag = lambda *tap: 3 if tap == (q.CLOCK, 0, q.GAP) else 0
        out, _ = pins.evaluate(q.install(53, 62, 2, BOOK, lag=lag))
        self.assertEqual([i for i, r in enumerate(out) if r.fault], [q.GAP, q.RX])
        self.assertEqual(out[q.RX].rx, ())

    def test_reject(self):
        for args in [(64, 0, 0), (0, -1, 0), (0, True, 0), (3, 2, 16)]:
            with self.assertRaises(RuntimeError):
                q.install(*args, BOOK)


if __name__ == "__main__":
    unittest.main()
