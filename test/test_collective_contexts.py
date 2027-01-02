"""Full-batch laws, costs and timing of the programmable closure array."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import contexts as ctx, context_pins as pins


def subsets(n):
    for x in range(1 << n):
        yield {v for v in range(n) if (x >> v) & 1}


class Contexts(unittest.TestCase):
    def check(self, p, **delays):
        states, groups, hits = p.history()
        rx = pins.readers(p)
        wires, nets = pins.layout(p, rx, **delays)
        self.assertEqual(nets, len(p.taps)+p.m+p.k)
        self.assertEqual(pins.words(p, rx)[:len(p.taps)*p.owners], p.transmit())
        _, events, stops, replies = pins.predicted(p, rx, wires, pins.times(p)[2]+64)
        self.assertEqual(events, list(pins.schedule(p, hits)))
        self.assertEqual(replies, tuple(pins.expected(p, rx, states, groups)))
        self.assertEqual(pins.observations(p, replies), (states,)*p.owners)
        for j, e in enumerate(events):
            count = sum(t < pins.times(p)[0] for t in e)
            self.assertEqual(stops[len(rx)+j], pins.times(p)[0]+12+8*(p.n-count))

    def test_basis(self):
        # Two arbitrary relations on a shared two by two basis.
        taps = tuple(product(range(2), repeat=2))
        rows = [frozenset(taps[i] for i in pick) for pick in subsets(4)]
        for seed in subsets(2):
            for a, b in product(rows, repeat=2):
                p = ctx.Program(2, 2, taps, frozenset(seed), ((a, b),))
                self.check(p)

    def test_knowledge(self):
        rng = Random(448)
        for m, k, n in product((1, 2, 5), (1, 3, 8), (1, 2, 6)):
            seed = {i for i in range(m) if rng.randrange(2)}
            facts = [[{(i, b) for i in range(m) for b in range(k) if not rng.randrange(3)}
                      for _ in range(n)] for _ in range(3)]
            p = ctx.pooled(m, k, seed, facts)
            expected = [ctx.vector(m, seed)]
            for step in zip(*facts, strict=True):
                union = set.union(*step)
                common = {b for b in range(k) if all((i, b) in union for i in seed)}
                seed = {i for i in range(m) if all((i, b) in union for b in common)}
                expected.append(ctx.vector(m, seed))
            self.assertEqual(p.history()[0], tuple(expected))
            self.check(p)

    def test_cascade(self):
        for stop in (True, False):
            p = ctx.inference(5, stop)
            for rows in p.offers:
                solo = ctx.Program(p.m, p.k, p.taps, p.seed, (rows,))
                self.assertEqual(solo.history()[0], ("1100000",)*6)
            self.assertEqual(p.history()[0][-1], "1100000" if stop else "1111111")
            self.check(p)

    def test_timing(self):
        dark = ctx.pooled(1, 1, set(), [[set()], [set()]])
        full = ctx.pooled(1, 1, {0}, [[set()], [set()]])
        near = ctx.pooled(2, 1, {0}, [[set()], [{(0, 0)}]])
        self.check(dark, back=1)
        self.check(near, skew=1)
        for p, probe, result in ((dark, {"back": 2}, "1"), (full, {"lag": 1}, "0"),
                                 (near, {"skew": 2}, "11")):
            rx = pins.readers(p)
            wires, _ = pins.layout(p, rx, **probe)
            _, _, _, values = pins.predicted(p, rx, wires, 768)
            self.assertNotEqual(p.history()[0][-1], result)
            self.assertEqual(pins.observations(p, values)[0][-1], result)

    def test_trigger(self):
        for d in range(1, 5):
            for seed in subsets(2*d+1):
                last = min((i for i in range(d) if {2*i, 2*i+1} <= seed), default=None)
                target = seed if last is None else seed | {2*d}
                for h in range(1, d+3):
                    plan = ctx.trigger(d, h, seed)
                    self.assertEqual(plan.history()[0][-1], ctx.vector(2*d+1, target))

    def test_material(self):
        for d in range(1, 13):
            for h in range(1, d+2):
                p = ctx.trigger(d, h, {0})
                q, r = divmod(d, h)
                self.assertEqual(p.k, 2*d+2**(q+int(bool(r))))
                self.assertEqual(len(p.taps), p.k+(h-r)*q*2**q+r*(q+1)*2**(q+1))

    def test_ring(self):
        for n in range(3, 9):
            for seed in subsets(n):
                good = seed | {(v+1) % n for v in seed}
                for p in range(1, n+2):
                    plan = ctx.rotate(n, p, seed)
                    self.assertEqual(len(plan.taps), 2*plan.m)
                    self.assertEqual(plan.history()[0][-1][:n], ctx.vector(n, good))
        for n, p in ((12, 4), (12, 12), (13, 5), (3, 1)):
            self.check(ctx.rotate(n, p, {1, n-1}))

    def test_rejections(self):
        with self.assertRaisesRegex(RuntimeError, "Wiring"):
            ctx.split(2, 1, {0}, [{(0, 0)}])
        with self.assertRaisesRegex(RuntimeError, "visible"):
            ctx.rotate(4, 3, {4})
        with self.assertRaisesRegex(RuntimeError, "Unsupported"):
            ctx.pooled(1, 1, set(), [[{(0, 1)}]])
        with self.assertRaisesRegex(RuntimeError, "positive"):
            ctx.trigger(2, 0, {1})


if __name__ == "__main__":
    unittest.main()
