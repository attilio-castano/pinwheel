from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import bank
from collective.flow import Program, Slot, Vote
from collective.flow_date_attach import Exit
from collective.flow_date_clock import Schedule, Timing, replay
from collective.flow_date_emit import emit, segments
from collective.flow_date_install import compile_dates, counts, install
from collective.flow_date_pins import wave_at
from collective.flow_dates import Date, Gap, arrange, first_free


def ladder(k):
    node = Date("start", 0)
    for j in range(k):
        node = first_free(*range(j), node)
    return node


def run(s, data, delays=()):
    delays = dict(delays)
    r = replay(s, counts(s, data), delays)
    return r, r.check(s, data, delays)


class Clocks(unittest.TestCase):
    def test_small(self):
        a, b = Date("a", 2), Date("b", 2)
        c = Timing(12, 5, 2)
        for root in (first_free(a, b), first_free(first_free(a, b), a)):
            layout = c.layout(root)
            for i, j, target in product(range(3), repeat=3):
                s = Schedule(layout, target, c)
                values = {"a": i, "b": j}
                expected = next(t for t in range(3) if t not in (i, j))
                if len(layout.units) > 3:
                    expected = next(t for t in range(3) if t not in (expected, i))
                for shifts in product(range(3), repeat=len(s.edges)):
                    r, _ = run(s, values, zip(s.edges, shifts, strict=True))
                    self.assertEqual(r.result, int(expected != target))

    def test_range(self):
        for p in (4, 5, 12, 255, 259):
            c = Timing(p, 0, 0)
            for k in range(3):
                s = Schedule(arrange(k), k, c)
                fixed = install(s, {})
                r, _ = run(s, {})
                self.assertEqual(r.start, (s.base+p*k,))
                self.assertEqual(r.result, 0)
                self.assertEqual(fixed.images[0].source.instructions[0].cell.low_cycles, p-3)
                self.assertEqual(len(fixed.images), 2)
        for args in ((3, 0), (12, 6), (258, 2), (19, 1, False)):
            with self.assertRaises(RuntimeError):
                Timing(*args)
        with self.assertRaisesRegex(RuntimeError, "counter"):
            install(Schedule(arrange(65535), 1), {})
        with self.assertRaisesRegex(RuntimeError, "Last wire"):
            Schedule(arrange(first_free(0)), 0, Timing(12, 5, 5))

    def test_depth(self):
        for k in range(6):
            s = Schedule(arrange(ladder(k)), k)
            lag = {e: 1 for e in s.edges}
            self.assertEqual(run(s, {"start": 0}, lag)[1][-1], k)
        with self.assertRaisesRegex(RuntimeError, "No timing"):
            Schedule(arrange(ladder(6)), 6)
        s = Schedule(arrange(ladder(6)), 6, Timing(12, 5, 0))
        lag = {e: 1 for e in s.edges if isinstance(s.units[e[0]].term, (Gap, Date))}
        r = replay(s, counts(s, {"start": 0}), lag)
        self.assertEqual(r.start[-1], s.origin(-1)+5*12)
        self.assertEqual(r.result, 1)
        node = 0
        for _ in range(200):
            node = first_free(node)
        s = Schedule(arrange(node), 0, Timing(12, 5, 5, 1))
        r, z = run(s, {}, {e: 5 if e[0] < 200 else 1 for e in s.edges})
        self.assertEqual(z, (0, 5)*100+(0,))
        self.assertEqual(r.result, 0)

    def test_quiet(self):
        s = Schedule(arrange(first_free(*range(64))), 64)
        q = s.quiet()
        a, b = install(s, {}), install(q, {})
        self.assertEqual((s.bounds()[-1], q.bounds()[-1]), (1, 1))
        self.assertEqual(a.counts, b.counts)
        self.assertEqual(run(s, {})[0].result, run(q, {})[0].result)
        self.assertEqual(b.budget()["last_start_end"], 245)
        self.assertEqual(b.budget()["tx_bits"], 0)
        for plan in b.plans:
            self.assertEqual(plan.frames[0][0], 0)
            self.assertEqual(set(bank.encode(plan, b.length)[245:b.release]), {"P"})
        source = compile_dates(s).scripts[0]
        self.assertEqual(source.compile(), a.images[0])
        for n in (4, 5, 513, 514, 515, 1031):
            x = source.delayed(n).compile()
            self.assertEqual(sum(row.cell.low_cycles+row.cell.high_cycles+2
                                 for row in x.source.instructions[:-3]), n)
        with self.assertRaisesRegex(ValueError, "64 available rows"):
            source.delayed(62*514).compile()

    def test_emit(self):
        for c in (Timing(), Timing(12, 2, 1), Timing(18, 8, 1)):
            for i, j in product(range(12), repeat=2):
                offsets = (0, i, j)
                if segments(c, offsets) is None:
                    continue
                length = c.width+c.step*max(offsets)
                trace = bytes(sum(1 << k for k, t in enumerate(offsets)
                                  if t*c.step <= x < t*c.step+c.width) for x in range(length))
                rows = (row for hold in emit(c, offsets) for row in hold.rows())
                self.assertEqual(b"".join(bytes([r.cell.low_enabled])*(r.cell.low_cycles+1)+
                                          bytes([r.cell.high_enabled])*r.cell.high_cycles+
                                          bytes([r.cell.low_enabled]) for r in rows), trace)
        self.assertIsNone(segments(Timing(), (0, 2)))
        self.assertEqual(segments(Timing(), (0, 1)), ((1, 10), (3, 7), (2, 10)))
        self.assertIsNone(segments(Timing(), (0, 5000)))

    def test_repeated(self):
        a = Date("a", 1)
        root = first_free(a, first_free(a, first_free(a)))
        self.assertGreater(len(Timing().layout(root).units), 4)  # a three-tick interval
        c = Timing(12, 2)
        direct = c.layout(root, reuse=False)
        self.assertEqual(len(direct.units), 6)
        compact = c.layout(root)
        self.assertEqual(len(compact.units), 4)
        self.assertEqual(compact.units[0].offsets, (0, 1, 2))
        s = Schedule(compact, 1, c)
        self.assertEqual(wave_at(s, 0, 0, 28), b"\1"*7+b"\3"*7+b"\6"*7+b"\4"*7)
        for v in range(2):
            self.assertEqual(run(s, {"a": v})[0].result,
                             run(Schedule(direct, 1), {"a": v})[0].result)

    def test_drains(self):
        for x, y in product(range(2), repeat=2):
            p = Program(2, (Slot(Vote(3, x+2*y)),))
            src = Exit(p, (("first", 0), ("second", 1)))
            a, b = src.date("first"), src.date("second")
            root = first_free(first_free(a, b), a)
            with self.assertRaisesRegex(RuntimeError, "one detector"):
                src.schedule(root, 2, reuse=False)
            s = src.schedule(root, 2)
            fixed = install(s, {}, source=src)
            _, _, labels, external = src.reference(s)
            r = replay(s, fixed.counts, external=external)
            r.check(s, labels)
            self.assertEqual(r.result, x ^ y)
            self.assertIn(5, [len(i.words) for i in fixed.images])
            with self.assertRaises(RuntimeError):
                install(s, labels, source=src)
            with self.assertRaisesRegex(RuntimeError, "detector"):
                src.schedule(first_free(a, first_free(a, first_free(a, b))), 1)

    def test_late_last(self):
        s = Schedule(arrange(Date("choice", 1)), 1)
        self.assertEqual(replay(s, (1,), {(0, 0): 6}).result, 1)
        self.assertEqual(replay(s, (1,), {(0, 0): 7}).result, 0)
        with self.assertRaisesRegex(RuntimeError, "Unknown edge"):
            s.shifts({(1, 0): 0})
        for data in ({}, {"choice": True}, {"choice": 2}):
            with self.assertRaises(RuntimeError):
                counts(s, data)
