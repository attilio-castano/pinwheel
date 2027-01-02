import sys
import unittest
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import allocation_pins as board
from collective.allocation import Market


def words(n):
    return ["".join(bits) for bits in product("01", repeat=n)]


class Allocation(unittest.TestCase):
    def test_unique(self):
        for n in (1, 2):
            for g, a, b in product(words(n), repeat=3):
                for caps in product(range(n+1), repeat=2):
                    p = Market((g,), (a, b), caps)
                    solutions = []
                    for x in product((0, 1, None), repeat=n):
                        candidate = tuple(tuple(j for j, who in enumerate(x) if who == i)
                                          for i in range(2))
                        if p.stable(candidate):
                            solutions.append(candidate)
                    self.assertEqual(solutions, [p.scan()[0]])

    def test_stability_can_cost_an_award(self):
        p = next(board.cases())
        self.assertEqual(p.scan(), (((0,), ()), (1, None), 2))
        self.assertFalse(p.stable(((1,), (0,))))
        self.assertFalse(p.stable(((0,), (0,))))

    def test_chain(self):
        n = 32
        a, b = board.chain(n, 0), board.chain(n, 1)
        self.assertEqual(a.scan()[0], ((),)+tuple((i,) for i in range(n-1)))
        self.assertEqual(b.scan()[0], tuple((i,) for i in range(n)))
        self.assertEqual(board.layout(a, 9234), board.layout(b, 9234))
        before, u = board.program(a, n)
        after, v = board.program(b, n)
        self.assertEqual([port.words for port in before], [port.words for port in after])
        different = [(i, j) for i, (h, k) in enumerate(zip(u, v, strict=True))
                     for j, (x, y) in enumerate(zip(h.frames, k.frames, strict=True)) if x != y]
        self.assertEqual(different, [(n+2, 0)])
        length = max(h.end for h in u)
        self.assertEqual(length, max(h.end for h in v))
        streams = [(board.bank.encode(h, length), board.bank.encode(k, length))
                   for h, k in zip(u, v, strict=True)]
        self.assertEqual([i for i, (x, y) in enumerate(streams) if x != y], [n+2])
        start, req, size = u[n+2].frames[0]
        self.assertEqual(req.opcode.name, "START")
        x, y = streams[n+2]
        self.assertEqual((x[:start], x[start+size:]), (y[:start], y[start+size:]))

    def test_supply(self):
        a, b = board.panel(0), board.panel(1)
        self.assertEqual(a.grants[0][1:], b.grants[0][1:])
        self.assertEqual(a.grants[1:], b.grants[1:])
        self.assertEqual(a.wants, b.wants)
        self.assertEqual(a.caps, b.caps)
        self.assertEqual((a.scan()[2], b.scan()[2]), (160, 161))
        self.assertEqual(board.layout(a, 21548), board.layout(b, 21548))

    def check(self, p, kind):
        ports, hosts = board.program(p)
        wires, nets = board.layout(p, kind)
        self.assertEqual(nets, 4*p.depth+1)
        self.assertEqual(len(ports), len(p.grants)+4*p.depth+(p.depth+2)//3+1)
        _, events, stops, replies = board.predicted(p, wires, max(h.end for h in hosts))
        jitter = board.validate(p, events, stops, replies, beyond=kind == "beyond")
        self.assertEqual(sum(jitter), p.depth*(2*p.n+3)+sum(p.caps))
        return events, stops, replies

    def test_boundaries(self):
        for p in board.cases():
            for kind in ("early", "late", "edge"):
                self.check(p, kind)
        g, h, x = self.check(board.small(), "edge")
        r, s, y = self.check(board.small(), "beyond")
        self.assertEqual((g, h), (r, s))
        self.assertEqual((x[1][1:], y[1][1:]), ("1000", "1100"))
        self.assertEqual(x[2:], y[2:])

    def test_mixed(self):
        rng = Random(2157)
        for _ in range(64):
            n, d, owners = rng.randrange(1, 12), rng.randrange(1, 7), rng.randrange(1, 4)
            def masks(k):
                return tuple("".join(rng.choices("0111", k=n)) for _ in range(k))

            p = Market(masks(owners), masks(d), tuple(rng.randrange(n+1) for _ in range(d)))
            self.check(p, rng.randrange(1024))

    def test_rejection(self):
        for cap in (-1, 2, False):
            with self.assertRaises(RuntimeError):
                Market(("1",), ("1",), (cap,))
        with self.assertRaises(RuntimeError):
            board.program(board.small(), reserve=2)
        with self.assertRaises(RuntimeError):
            board.program(board.small(), reserve=65535)
        with self.assertRaises(RuntimeError):
            board.read(3, 1, 0, "0110", board.T+4)
        with self.assertRaises(RuntimeError):
            board.read(3, 1, 0, "0100", board.T+4)
        with self.assertRaises(RuntimeError):
            board.timestamp(board.T+6, board.T)
        with self.assertRaises(RuntimeError):
            board.quantity(3, 1, 1, board.T+board.HALF+4)
