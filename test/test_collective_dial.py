"""Earlier requests and grants on the same two priority buses."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import dial, dial_trials as trials, quiet as q, quiet_pins as pins
from collective.dial import DEFAULT, avoid, needs
from collective.showcase import BOOK


class Addresses(unittest.TestCase):
    def test_local_edit(self):
        args = 49, 62, 2, BOOK
        base = q.install(*args)
        for test, step in ((None, 18), (needs(1), 9), (avoid(0), 36), (needs(0), 45)):
            program = DEFAULT.edit("B", 2, test)
            with patch.object(dial.Program, "grants", side_effect=AssertionError):
                net = q.install(*args, program=program)
            self.assertEqual(net.wires, base.wires)
            self.assertEqual(net.budget(), base.budget())
            self.assertEqual([p.frames for p in net.plans], [p.frames for p in base.plans])
            for i, (x, y) in enumerate(zip(net.images, base.images, strict=True)):
                if i != 8:
                    self.assertEqual(x, y)
            x, y = (p.images[8].words for p in (net, base))
            self.assertEqual(x, (y[0] - (step << 11), y[1], y[2] + (step << 3), y[3]))
            out, _, row = pins.forecast(net, *args, program=program)
            self.assertEqual(row["answer"], int(test == needs(0)))
            self.assertEqual(out[8].hits, (290 if test == needs(0) else 328-step,))

    def test_three_probes(self):
        for name, rule in trials.NAMES.items():
            program = DEFAULT.edit("B", 2, rule)
            series = trials.make(name).job
            self.assertEqual(series.budget()["rx_bits"], 3)
            bits = ""
            for a, b in trials.PROBES:
                one = q.install(a, b, 2, BOOK, program=program)
                self.assertEqual(series.images, one.images)
                out, _, _ = pins.forecast(one, a, b, 2, BOOK, program=program)
                bits += str(out[q.RX].rx[0])
            self.assertEqual(trials.identify(bits), name)
        self.assertIsNone(trials.identify("111"))

    def test_schedule(self):
        labels = set()
        for group, lag, names in trials.groups():
            for name in names:
                labels.add(trials.label(group, name))
                series = trials.make(name, lag).job
                parts = list(trials.transfers(series, name))
                self.assertEqual([[pins.start(p) for p in one.plans[6:9]] for one in parts],
                                 [[0, 0, 1], [0, 1, 1], [1, 1, 1]])
                # Replay the wrong START operand in round two.
                plan = series.plans[7].frames
                t, u, k = plan[2]
                plan[2] = (t, plan[0][1], k)
                with self.assertRaisesRegex(RuntimeError, "START operands"):
                    list(trials.transfers(series, name))
        self.assertEqual(len(labels), 7)

    def test_erase(self):
        for rule in (avoid(1), needs(1)):
            program = DEFAULT.edit("B", 2, rule)
            free = DEFAULT.edit("B", 2, None)
            for bit in (0, 1):
                args = 3, 4+2*bit, 2, BOOK
                for delay in (3, 4):
                    def late(i, k, j):
                        return delay if (i, k, j) == (7, 1, 8) else 2
                    net = q.install(*args, program=program, lag=late)
                    self.assertEqual(program.effective(net.wires), free)
                    out, _, row = pins.forecast(net, *args, program=program)
                    expected, _ = pins.evaluate(q.install(*args, program=free))
                    self.assertEqual([o.drive for o in out], [o.drive for o in expected])
                    self.assertFalse(row["faults"])

    def test_reject(self):
        for change in (("A", 3, avoid(2)), ("A", 4, needs(4)), ("B", 2, avoid(2)),
                       ("B", 0, needs(1)), ("B", 6, None), ("C", 4, None),
                       ("A", True, None), ("B", 4, 1)):
            with self.assertRaises(RuntimeError):
                DEFAULT.edit(*change)
        with self.assertRaises(RuntimeError):
            DEFAULT.effective(q.wiring(3))
        with self.assertRaises(RuntimeError):
            q.series((), 2, BOOK)


if __name__ == "__main__":
    unittest.main()
