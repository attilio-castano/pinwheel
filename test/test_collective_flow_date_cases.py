from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import flow_date_cases as demos
from collective.flow_date_clock import replay
from collective.flow_date_install import install
from collective.flow_return_install import install as join
from collective.flow_return_raw import run, verify


def check(s, values, source=None):
    delays = demos.full(s)
    fixed = install(s, values, delays, source=source)
    dates = dict(values)
    starts = {}
    if source is not None:
        _, _, labels, starts = source.reference(s)
        dates.update(labels)
    t = replay(s, fixed.counts, delays, external=starts)
    return t.result, t.check(s, dates, delays), fixed.budget()


class Cases(unittest.TestCase):
    def test_large(self):
        for quiet in (False, True):
            o = demos.permutation()
            c = demos.colors()
            if quiet:
                o, c = o.quiet(), c.quiet()
            for i in (0, 1):
                a, z, price = check(o, demos.offers(i))
                self.assertEqual((a, z[-1], price["devices"], price["nets"]), (i, 5, 66, 2))
                b, z, price = check(c, {"x": 0, "y": i+1})
                self.assertEqual((b, max(z), price["devices"]), (i, 4, 49))
                if quiet:
                    self.assertEqual(price["last_start_end"], 245)
        d = demos.colors(reuse=False)
        self.assertGreater(len(d.units), len(c.units))
        self.assertEqual(check(d, {"x": 0, "y": 2})[0], 1)

    def test_small(self):
        spec, s = demos.table()
        self.assertEqual(spec.minimum(), 1)
        for (x,), y in spec.rows:
            self.assertEqual(check(s, {"channel": x})[0], y)
        for i in (0, 1):
            src, s = demos.exact(i)
            self.assertEqual(check(s, {}, src)[0], 1-i)
            for j in (0, 1):
                src, s = demos.equal(i, j)
                self.assertEqual(check(s, {}, src)[0], i ^ j)

    def test_duty(self):
        for bit in (0, 1):
            self.assertEqual(demos.shifts(bit).reference(), (37 if bit else 17, 42))
            for keep in (False, True):
                crew, reader = demos.duty(bit, keep=keep)
                for d in ((), demos.last(crew), demos.last(crew, 0)):
                    f = join(crew, *reader, d)
                    traces, contacts = run(f)
                    self.assertEqual(verify(f, traces, contacts), (4, 2) if bit else (2, 1))
                    self.assertEqual(traces[-1].answer, 1-bit)
                    self.assertEqual(f.budget()["sites"], [18 if keep else 12, 4, 1])
