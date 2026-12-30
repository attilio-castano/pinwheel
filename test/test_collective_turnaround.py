"""Direction sharing, half-step readout and boundary tests."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import crossings, turn_pins as pins
from collective.programs import binary
from collective.relation_rings import Rings
from collective.turnaround import Turn


class Turnaround(unittest.TestCase):
    def check_product(self, rings, seed, stacks, *, complete=False):
        plan = Turn.compile(rings, seed, stacks)
        states, fired = plan.history()
        target = rings.product(seed, stacks)
        bit, rows = plan.read(plan.replies(states))
        self.assertEqual(bit, "1" in target[-1])
        self.assertTrue(all((r is None and not complete) or r == a
                            for r, a in zip(rows, target, strict=True)))
        self.assertEqual(len(states), len(fired)+1)
        words = plan.transmit()
        self.assertEqual(len(words), 4+len(stacks)*len(rings.taps()))
        for i, stack in enumerate(stacks):
            out = ["-"]*len(stack)
            for c in range(len(stack)):
                w = ["?"]*(rings.p*rings.q)
                for k, j, (a, b) in rings.contacts(c):
                    u = a*rings.shape(c)[1]+b
                    self.assertEqual(w[u], "?")
                    w[u] = words[4+k*len(stacks)+i][j]
                out[c] = "".join(w)
            self.assertEqual(tuple(out), stack)

    def test_two_turns(self):
        for r in (Rings(1, 2, 1), Rings(2, 1, 2)):
            for mask in range(1 << r.p):
                seed = {i for i in range(r.p) if mask & (1 << i)}
                for stack in product(("00", "01", "10", "11"), repeat=4):
                    self.check_product(r, seed, (stack,))

    def test_programs(self):
        rng = Random(5761)
        for p, q in product(range(1, 8), repeat=2):
            for l in (p, p*q, p*q+1):
                r = Rings(p, q, l)
                seed = {i for i in range(p) if rng.randrange(2)}
                stacks = tuple(tuple(binary(rng.randrange(4) for _ in range(p*q)) for _ in range(6))
                               for _ in range(3))
                self.check_product(r, seed, stacks)

    def test_last_write_unobserved(self):
        r = Rings(3, 2, 3)
        plan = Turn.compile(r, {0}, (("111111", "000111"),))
        states, _ = plan.history()
        # Some receivers saw the old zero, but the final update can change it.
        self.assertEqual(r.product({0}, (("111111", "000111"),)), ("11", "111"))
        self.assertEqual(plan.read(plan.replies(states)), (True, (None, None)))

    def test_panel(self):
        r = Rings(15, 16, 60)
        for changed in (False, True):
            stacks = crossings.severed(r, 24, join=changed)
            seed = range(15)
            self.check_product(r, seed, stacks, complete=True)
            plan = Turn.compile(r, seed, stacks)
            self.assertEqual(sum(map(len, plan.transmit())), 12028)
            self.assertEqual(plan.observe().count(None), 41)
            self.assertEqual(len(pins.layout(plan)[0]), 308)

    def test_mask(self):
        r = Rings(2, 3, 6)
        full, dark = "1"*6, "0"*6
        for values in product([full, dark], repeat=4):
            plan = Turn.compile(r, {0}, (values, (full,)*4))
            wires, _ = pins.layout(plan)
            states, moves = plan.history()
            _, events, stops, replies = pins.predicted(plan, wires, 1024)
            self.assertEqual(events, list(pins.schedule(plan, moves)))
            self.assertEqual(replies, pins.expectation(plan, states))
            self.assertLess(max(stops), 1024)
            self.assertEqual(pins.observations(plan, replies)[0][0], dark not in values)

    def test_slower(self):
        r = Rings(2, 3, 6)
        for u, join in product(range(5, 9), [False, True]):
            stacks = crossings.severed(r, 4, join=join)
            plan = Turn.compile(r, {0, 1}, stacks, half=u)
            history, actions = plan.history()
            for d in (0, 1):
                wires, _ = pins.layout(plan, d*(u-4), d*(u-3), d*(u-3))
                _, events, _, rx = pins.predicted(plan, wires, 1536)
                self.assertEqual(events, list(pins.schedule(plan, actions)))
                self.assertEqual(rx, pins.expectation(plan, history))
                self.assertEqual(pins.observations(plan, rx),
                                 ((join, r.product({0, 1}, stacks)),)*2)

    def test_reject(self):
        with self.assertRaisesRegex(RuntimeError, "round trips"):
            Turn.compile(Rings(1, 1, 1), set(), (("0",),))
        with self.assertRaisesRegex(RuntimeError, "Probe range"):
            pins.layout(Turn.compile(Rings(1, 1, 1), {0}, (("0", "1"),)), lag=4)


if __name__ == "__main__":
    unittest.main()
