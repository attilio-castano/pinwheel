"""Clock and pin conventions shared by Flow front ends."""
from pathlib import Path
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.calendar import Window
from collective.flow import Every, Hold, Script, Wait, place, sinks


class Contacts(unittest.TestCase):
    def test_seven(self):
        question = Every(11, at=9, until="00", within=1, last=("0", "0"))
        script = Script(question)
        self.assertEqual(script.compile().words, (0x404c900000000039, 2))
        timing = script.inspect(1)
        self.assertEqual(timing.words, 2)
        poll, = timing.questions
        self.assertEqual((poll.first, poll.last), (Window(9, 9),)*2)
        self.assertEqual((poll.first_fault, timing.retained), (12, Window(14, 14)))
        skipped = script.inspect(0)
        self.assertEqual((skipped.questions, skipped.retained), ((), Window(3, 3)))

    def test_wait_at_start_and_after_stalls(self):
        # The local drive is invisible to the first raw test.
        script = Script(Wait("-0", drive="1", within=4),
                        Every(12, at=7, until="1", within=3, sample=1, send=2, invert=True),
                        Hold(8), Wait("11"))
        timing = script.inspect(3)
        a, b, c = timing.questions
        self.assertEqual((a.first, a.first_fault), (Window(0, 3), 6))
        self.assertEqual((b.first, b.last, b.first_fault), (Window(9, 14), Window(33, 42), 14))
        self.assertEqual((c.first, c.first_fault), (Window(47, None), None))
        self.assertEqual((timing.tx_bits, timing.rx_bits, timing.retained), (3, 3, Window(51, None)))
        self.assertEqual(script.inspect(0).tx_bits, 0)

    def test_place(self):
        for guarded in (False, True):
            question = Every(13, at=7, sample=1, until="" if guarded else None)
            for t in (7, 9, 11, 521, 522, 7+514*62):
                script = Script(*place(t, question))
                timing = script.inspect(2)
                rows = script.compile().source.instructions
                low = rows[-2].cell.low_cycles
                self.assertEqual(low+guarded, 7)
                self.assertEqual(timing.words, 2+(t-7+513)//514)
                self.assertEqual(timing.questions[0].last, Window(t+13, t+13))
                self.assertEqual(timing.retained, Window(t-7+29, t-7+29))
            for t in (6, 8, 10):
                with self.assertRaises(ValueError):
                    place(t, question)
        self.assertEqual(place(10, Wait("1")), (Hold(10), Wait("1")))

    def test_two_ticks_without_changing_period(self):
        sample = Every(3, at=1, sample=0)
        base = Script(sample, idle="0", fault=True)
        self.assertIs(base.delayed(0), base)
        shifted = base.delayed(2)
        self.assertEqual(shifted, Script(Wait(""), sample, idle="0", fault=True))
        self.assertEqual(place(3, sample), shifted.steps)
        self.assertEqual(place(2, Wait("1")), (Wait(""), Wait("1")))
        # The spacer records a real hit, but requires no input condition.
        pulse = [1]*3 + [0]*4 + [1]*3
        run = shifted.trace(3, pulse)
        self.assertEqual((run.hits, run.samples, run.rx), ((0,), (3, 6, 9), "001"))
        self.assertEqual((run.outcome, run.retained), ("fault", 14))
        self.assertEqual(shifted.inspect(3).retained, Window(14, 14))
        for gap in (-1, False, 1, 3, 62*514+1):
            with self.assertRaises(ValueError):
                base.delayed(gap)

    def test_long_spans_and_changed_drive(self):
        for n in range(4, 1035):
            rows = list(Hold(n, "-1").rows())
            self.assertEqual(len(rows), (n+513)//514)
            self.assertEqual(sum(r.cell.low_cycles+r.cell.high_cycles+2 for r in rows), n)
            self.assertTrue(all(r.cell.low_levels == r.cell.high_enabled == 2 for r in rows))
        row, = Hold(514, "1-0", change=(257, "-1")).rows()
        self.assertEqual((row.cell.low_cycles, row.cell.high_cycles), (256, 256))
        self.assertEqual((row.cell.low_enabled, row.cell.high_enabled), (5, 2))
        self.assertEqual([sinks(i) for i in range(8)], ["", "0", "-0", "00", "--0", "0-0", "-00", "000"])

    def test_strict_shapes_and_effects(self):
        one = Every(3, at=1)
        for bad in ((), (Wait("0"),), (one, one), (1, one), (Hold(3), one),
                    (Hold(515, change=(257, "0")), one), (Hold(4, change=(3, "")), one),
                    (Hold(4, change=(True, "")), one), (Hold(62*514+1), one),
                    (Hold(514), Hold(62*514), one), (Wait("000"), one), (Wait("1", within=0), one),
                    (Wait(None), one), (Wait("10", drive="----"), one), (Wait("0", within=True), one)):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                Script(*bad).compile()
        for kw in (dict(at=1, until="0"), dict(at=2, within=5), dict(at=1, sample=True),
                   dict(at=1, send=3), dict(at=1, send=False), dict(at=1, drive="10"),
                   dict(at=1, drive=("1", "1"), last=("0", "1")), dict(at=1, invert=True),
                   dict(at=1, until="0x"), dict(at=False)):
            with self.subTest(kw=kw), self.assertRaises(ValueError):
                Script(Every(11, **kw)).compile()
        for n in (-1, True, 65536):
            with self.assertRaises(ValueError):
                Script(one).inspect(n)
        self.assertEqual(Script(one, fault=True).inspect(65535).retained.earliest, 65535*3+3)

    def test_core_is_pure(self):
        subprocess.run([sys.executable, "-I", "-B", "-S", "-c", """
import sys
sys.path.insert(0, "scripts")
for name in ("streaming_wire_cases", "streaming_rtl", "collective.bank",
             "collective.bench", "collective.parallel", "collective.duplex"):
    sys.modules[name] = None
from collective.flow import Every, Script, Date, first_free, probe
if Script(Every(3, at=1)).inspect(3).words != 2:
    raise RuntimeError("Different image")
probe(first_free(0, Date("a", 3)), at=1)
"""], cwd=Path(__file__).resolve().parents[1], check=True)
