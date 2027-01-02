"""Costs, local compilation and the critical arrival times of the one-wire board."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import demo_fold, fold
from collective.fold_pins import GREATER, forecast
from collective.quiet_pins import start


class Fold(unittest.TestCase):
    def test_install(self):
        base = GREATER.install(0)
        self.assertEqual([len(p.words) for p in base.images], [3, 5, 5, 5, 4, 37, 7])
        cost = base.budget()
        self.assertEqual((cost["devices"], cost["words"], cost["commands"]), (7, 66, 89))
        self.assertEqual((cost["wall"], cost["service"], cost["nets"]), (12532, 21811, 1))
        self.assertEqual((cost["edges"], cost["tx_bits"], cost["rx_bits"]), (87724, 0, 1))
        for x in range(64):
            job = GREATER.install(x)
            self.assertEqual((job.images, job.wires), (base.images, base.wires))
            for i, p in enumerate(job.plans):
                self.assertEqual(start(p), x >> i & 1 if i < 6 else 1)
                self.assertEqual(p.frames[1:], base.plans[i].frames[1:])

    def test_table(self):
        before = GREATER.images()
        for x in range(64):
            self.assertEqual(GREATER[x], (x % 8 > x // 8))
            after = fold.Table(GREATER.word ^ (1 << x)).images()
            changes = [(i, j, a ^ b) for i in range(7)
                       for j, (a, b) in enumerate(zip(before[i].words, after[i].words, strict=True))
                       if a != b]
            self.assertEqual(changes, [(5, 4+(x ^ 47)//2, 1 << (22 if x & 1 else 28))])

    def test_address(self):
        for x in range(64):
            for lags in product(range(3), repeat=6):
                plan = forecast(x, lags)
                self.assertEqual(plan["selected"], x)
                self.assertEqual(plan["ticks"]//14, x ^ 47)
                self.assertLess(plan["ticks"] % 14, 13)
                self.assertLess(max(plan["stops"]), fold.CLOSE)
            late = forecast(x, (0, 0, 0, 0, 3, 0))
            self.assertEqual(late["selected"], x | 1)

    def test_widths(self):
        for width, wall, ticks in ((27, 12468, 864), (28, 12532, 896), (29, 12596, 928)):
            table = fold.Table.of(lambda x: (x & 7) > (x >> 3), width)
            job = table.install(18, lag=fold.late)
            c = job.budget()
            self.assertEqual((c["wall"], c["service"], c["words"], c["edges"]), (wall, 21811, 66, 7*wall))
            self.assertEqual(c["release"], wall-10052)
            law = fold.TIMINGS[width]
            self.assertEqual(ticks, 32*width)
            for x in range(64):
                for lag in product(range(3), range(3), range(3), range(3), range(4), range(3)):
                    p = forecast(x, lag, width)
                    slip = lag == (0, 0, 0, 0, 3, 0)
                    expected = {27: x ^ 1, 28: x | 1, 29: x}[width] if slip else x
                    self.assertEqual(p["selected"], expected)
                    self.assertEqual(p["ticks"], law.pos(x ^ 47) + 10 + lag[4] - sum(lag[:4]) - lag[5])
                    self.assertLess(p["ticks"], ticks)
                    self.assertLess(max(p["stops"]), job.release)

    def test_choose(self):
        self.assertEqual([GREATER.fastest([x]).pitch for x in (17, 19, 18)], [27, 28, 29])
        self.assertEqual(GREATER.fastest().pitch, 29)
        self.assertEqual(GREATER.fastest(range(1, 64, 2)).pitch, 28)
        self.assertEqual(fold.Table.of(lambda x: x >= 32).fastest().pitch, 27)
        for table in (*demo_fold.NAMED.values(), fold.Table(1 << 63), fold.Table(0)):
            for w in (27, 28, 29):
                t = fold.Table(table.word, w)
                failures = [x for x in range(64) if t[x] != t[forecast(x, (0, 0, 0, 0, 3, 0), w)["selected"]]]
                self.assertEqual(t.exposed(), failures)
                self.assertEqual(len(failures), {27: 2, 28: 1, 29: 0}[w] * len(table.exposed()))

    def test_edit(self):
        for name, table in demo_fold.NAMED.items():
            self.assertEqual(demo_fold.parse(name), table)
            self.assertEqual(demo_fold.parse(f"{table.word:016X}"), table)
        for bad in ("", "0001", "g"*16, "0"*17, "greater ", "-1"):
            with self.assertRaises(RuntimeError):
                demo_fold.parse(bad)
        for lag, marker in ((-1, 2), (0, 4), (3, 0), (0, None)):
            with self.assertRaises(RuntimeError):
                demo_fold.Trial(0, GREATER, lag, marker)
        tie, operand, rule, edge, slip, short, repair = demo_fold.tour()
        self.assertEqual(short.table, demo_fold.parse("greater", "27"))
        self.assertEqual(repair.table, demo_fold.parse("greater", "auto"))
        self.assertEqual(repair.install().job.wires, slip.install().job.wires)
        held = tie.install().job
        changed = operand.install().job
        self.assertEqual((held.images, held.wires), (changed.images, changed.wires))
        self.assertEqual(rule.table.word ^ tie.table.word, 1 << tie.x)
        self.assertEqual(operand.x, tie.x | 1)
        left, right = edge.install().job, slip.install().job
        self.assertEqual(left.images, right.images)
        self.assertEqual([p.frames for p in left.plans], [p.frames for p in right.plans])
        self.assertEqual(right.wires, fold.wiring(fold.late))
        taps = [(j, a, b) for j in range(7)
                for a, b in zip(left.wires[j][0], right.wires[j][0], strict=True) if a != b]
        self.assertEqual(taps, [(6, fold.bank.Tap(4, 0, 2), fold.bank.Tap(4, 0, 3))])

    def test_reject(self):
        for bad in (True, 26, 30, 27.0, None):
            with self.assertRaises(RuntimeError):
                fold.Table(0, bad)
        with self.assertRaises(RuntimeError):
            GREATER.fastest([64])
        for bad in (True, -1, 1 << 64, 1.5):
            with self.assertRaises(RuntimeError):
                fold.Table(bad)
            with self.assertRaises(RuntimeError):
                GREATER.install(bad)
        with self.assertRaises(RuntimeError):
            GREATER.install(64)
        with self.assertRaises(RuntimeError):
            fold.Table.of(lambda x: 2)
