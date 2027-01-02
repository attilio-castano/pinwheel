"""Closed scripts with named passive wires. No simulator needed here."""
from itertools import product
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]

from collective.calendar import execute
from collective.flow import Every, Hold, Script, Site, Wait, fabric, nets
from collective.protocols import hx711, i2c, spi
from collective.slots import Tap
from examples.spread import spread


class Spread(unittest.TestCase):
    def test_all_readings(self):
        # At the listener each source covers [3+3*x+d, 24+3*x+d).
        # Test an arbitrary independent delay of zero or one per path.
        readers = [spread(k).scripts[-1] for k in range(8)]
        for values, lag in product(product(range(8), repeat=3), product(range(2), repeat=3)):
            starts = [3+3*x+d for x, d in zip(values, lag)]
            raw = bytearray([3])*74
            for t in starts:
                raw[t:t+21] = bytes([2])*21
            for k, reader in enumerate(readers):
                run = execute(reader, 1, raw)
                self.assertEqual(run.hits, (min(starts),))
                self.assertEqual(run.samples, (min(starts)+22+3*k,))
                self.assertEqual(run.rx, str(int(max(values)-min(values) <= k)))
                self.assertLessEqual(run.retained, 52+3*k)

    def test_one_tick_too_far(self):
        # Equal readings with delays 0,1,0 and unequal 0,1,0 with
        # delays 2,0,2. Exactly the same input from first low on.
        reader = spread().scripts[-1]
        for t in (3, 5):
            raw = [3]*t + [2]*22 + [3]*30
            run = reader.trace(1, raw)
            self.assertEqual((run.hits, run.samples, run.rx, run.retained), ((t,), (t+22,), "1", t+27))

    def test_price_and_edit(self):
        program = spread()
        with patch.object(Script, "compile", side_effect=AssertionError("Used runtime inputs")):
            first = program.load(dict(a=0, b=1, c=0, reader=1))
            second = program.load(dict(a=0, b=0, c=0, reader=1), lag={"a": 1})
        self.assertIs(first.images, second.images)
        self.assertEqual(first.images[:-1], spread(1).images[:-1])
        self.assertNotEqual(first.images[-1], spread(1).images[-1])
        self.assertEqual(nets(first.wires), {((0, 0), (1, 0), (2, 0)): ((3, 0),)})
        self.assertEqual(second.wires[3][0], (Tap(0, 0, 1), Tap(1, 0), Tap(2, 0)))
        self.assertEqual(first.deadline, second.deadline)
        self.assertEqual(first.budget(), second.budget())
        bill = first.budget()
        self.assertEqual((bill["words"], bill["commands"], bill["nets"]), (12, 26, 1))
        self.assertEqual((bill["wall"], bill["service"], bill["edges"]), (1967, 6376, 7868))
        self.assertEqual((bill["tx_bits"], bill["rx_bits"], first.deadline), (0, 1, 52))
        changed = [(i, j) for i, (p, q) in enumerate(zip(first.plans, second.plans))
                   for j, (x, y) in enumerate(zip(p.frames, q.frames, strict=True)) if x != y]
        self.assertEqual(changed, [(1, 0)])


class Fabric(unittest.TestCase):
    def test_launch(self):
        program = Script(Wait("1"), Every(3, at=1, sample=0))
        plan = fabric(a=Site(program))
        self.assertEqual(plan.load({"a": 64}, deadline=197).budget()["rx_bits"], 64)
        for counts, options in [({}, {}), ({"a": 1}, {}), ({"a": 1}, {"deadline": 7}),
                                ({"a": 65}, {"deadline": 200}),
                                ({"a": 1}, {"lag": -1, "deadline": 100}),
                                ({"a": 1}, {"lag": {"b": 0}, "deadline": 100}),
                                ({"a": 1, "b": 0}, {"deadline": 100})]:
            with self.assertRaises(RuntimeError):
                plan.load(counts, **options)
        with self.assertRaises(ValueError):
            plan.load({"a": True}, deadline=100)

    def test_passive_limits(self):
        one = Every(3, at=1)
        for script in (hx711(), spi(), i2c(), Script(Hold(4, "1"), one),
                       Script(one, idle="0"), Script(Wait("0", drive="1"), one),
                       Script(Every(3, at=1, last=("-1", "0"))), Script(one, fault=True)):
            with self.assertRaises(RuntimeError):
                fabric(a=Site(script))
        for ports in (dict(inputs=("missing",)), dict(outputs=("unused",)),
                      dict(inputs=("a", "b", "c")), dict(inputs="aa"),
                      dict(outputs=(None, None, None, "pin"))):
            with self.assertRaises(RuntimeError):
                fabric(a=Site(Script(one), **ports))
        with self.assertRaises(RuntimeError):
            fabric()

    def test_feedback_and_guard(self):
        script = Script(Wait("1", drive="0", within=1), Every(3, at=1, sample=0))
        job = fabric(one=Site(script, inputs=("loop",), outputs=("loop",))).load({"one": 3})
        self.assertEqual(job.wires, (((Tap(0, 0),), ()),))

        def observed(run):
            return run.hits, run.samples, run.rx, run.retained

        self.assertEqual(observed(script.trace(3, [3, 3, 2, 2]+[3]*10)), ((0,), (3, 6, 9), "011", 14))
        self.assertEqual(observed(script.trace(0, [3, 3, 2, 2])), ((0,), (), "", 5))
        self.assertEqual(script.trace(1, [2, 3, 3]).outcome, "timeout")
        guarded = Script(Every(4, at=2, sample=1, until="0", within=3))
        run = guarded.trace(2, [3]*4+[0]+[3]*4+[2])
        self.assertEqual(observed(run), ((4, 9), (4, 9), "01", 14))
