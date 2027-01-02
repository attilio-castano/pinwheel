"""Exercise the public authoring path without CAD, simulator or private inputs at compile time."""
from dataclasses import replace
from itertools import product
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]

from collective import bank
from collective.dates import Date, first_free, probe, Specification, Timing
from collective.flow_date_clock import replay
from collective.flow_date_install import compile_dates, install
from collective.flow_dates import Layout
from examples.second_spare import radio


class Author(unittest.TestCase):
    def test_two_spares(self):
        program = radio()
        s = program.schedule
        self.assertEqual(s.bounds(), (0, 0, 1, 2))
        self.assertEqual((s.layout.ports, s.layout.nets, s.layout.depth), ({"a": 3, "b": 3}, 3, 2))
        self.assertEqual([len(im.words) for im in program.images], [6, 6, 4, 4, 3])
        self.assertEqual(tuple(p.compile() for p in program.scripts), program.images)
        probe, = program.scripts[-1].inspect(1).questions
        self.assertEqual((probe.first.earliest, probe.last.latest), (s.sample-90,)*2)
        for a, b in product(range(4), repeat=2):
            values = {"a": a, "b": b}
            unused = sorted(set(range(4)) - {a, b})
            self.assertEqual(s.layout.evaluate(values)[-2:], tuple(unused[:2]))
            job = program.load(values)
            self.assertIs(job.images, program.images)
            self.assertEqual(tuple(map(bank.start, job.plans)), (b+1, a+1, 1, 1, 1))
            self.assertEqual([len(x) for x, y in job.wires if not y], [0, 0, 2, 3, 1])
            for shifts in product(range(2), repeat=len(s.edges)):
                delays = dict(zip(s.edges, shifts, strict=True))
                row = replay(s, job.counts, delays)
                row.check(s, values, delays)
                self.assertEqual(row.result, int(unused[1] != 3))

    def test_same_calendar_one_count(self):
        with patch.object(Layout, "evaluate", side_effect=AssertionError("Host evaluated the result")):
            program = radio()
            with patch("collective.contacts.Script.compile", side_effect=AssertionError("Recompiled")), \
                    patch("collective.contacts.lower", side_effect=AssertionError("Reassembled")):
                old, new = (program.load({"a": 2, "b": b}) for b in (2, 0))
        self.assertEqual(old.wires, new.wires)
        self.assertEqual(old.budget(), new.budget())
        cost = new.budget()
        self.assertEqual([cost[k] for k in ("devices", "words", "commands", "nets", "service",
                                           "last_start_end", "sample", "release", "wall",
                                           "edges", "tx_bits", "rx_bits")],
                         [5, 23, 40, 3, 9806, 245, 327, 335, 2792, 13960, 0, 1])
        changed = []
        for i, (one, two) in enumerate(zip(old.plans, new.plans, strict=True)):
            self.assertIsNot(one, two)
            self.assertEqual(set(bank.encode(one, old.length)[245:335]), {"P"})
            for (t, req, n), (u, nxt, m) in zip(one.frames, two.frames, strict=True):
                self.assertEqual((t, n), (u, m))
                if req != nxt:
                    changed.append((i, t, req.logical ^ nxt.logical))
        self.assertEqual(changed, [(0, 0, 2 << 96)])

    def test_last_legal_tick_and_first_silent_error(self):
        s = radio().schedule
        late = {e: 1 for e in s.edges}
        late[3, 0] = 4
        values = {"a": 0, "b": 0}
        s = replace(s, clock=Timing(last=4))
        program = compile_dates(s)
        job = program.load(values, delays=late)
        ok = replay(s, job.counts, late)
        self.assertEqual(ok.check(s, values, late), (0, 0, 1, 2))
        self.assertEqual(ok.result, 1)
        late[3, 0] += 1
        with self.assertRaisesRegex(RuntimeError, "Last wire"):
            replace(s, clock=Timing(last=5))
        with self.assertRaisesRegex(RuntimeError, "outside"):
            program.load(values, delays=late)
        # Only the research path allows the deliberate violation.
        broken = install(s, values, late)
        self.assertEqual(job.images, broken.images)
        self.assertEqual(job.budget(), broken.budget())
        self.assertEqual(replay(s, broken.counts, late).result, 0)

    def test_noncausal_table_requires_one_date(self):
        spec = Specification((Date("x", 2),), (((1,), 1), ((2,), 0)))
        self.assertEqual(spec.minimum(), 1)
        with self.assertRaisesRegex(RuntimeError, "before a distinguishing input"):
            spec.compile(0)
        network = probe(spec.compile(), at=1)
        for x in (1, 2):
            job = network.load({"x": x})
            self.assertEqual(replay(job.schedule, job.counts).result, int(x == 1))

    def test_validation_and_constants(self):
        p = radio()
        for data in ({}, {"a": 0}, {"a": 0, "b": 1, "c": 0}, None):
            with self.assertRaisesRegex(RuntimeError, "local input"):
                p.load(data)
        for bad in (4, -1, False, "two"):
            with self.assertRaisesRegex(RuntimeError, "b in 0..3"):
                p.load({"a": 0, "b": bad})
        for bad in (None, (1,), [(False, 0)], {(False, 0): 1}, {(0, 0): True}, {(0, 0): -1},
                    [((0, 0), 7), ((0, 0), 0)]):
            with self.subTest(bad=bad), self.assertRaisesRegex(RuntimeError, "delay"):
                p.load({"a": 0, "b": 0}, delays=bad)
        with self.assertRaisesRegex(RuntimeError, "counter"):
            probe(Date("overflow", 65535), at=0)
        with self.assertRaisesRegex(RuntimeError, "Invalid probe"):
            probe(first_free(0), at=2)
        job = probe(first_free(), at=0).load({})
        self.assertEqual(replay(job.schedule, job.counts).result, 0)
        self.assertEqual(job.budget()["devices"], 2)


if __name__ == "__main__":
    unittest.main()
