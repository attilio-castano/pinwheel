"""Check every small matrix and every possible small report, including the false ones."""
import itertools
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import alignment as al
from collective.alignment_pins import FIRST, STEP, cut, offer, recover, released, source


def matrices(m, n):
    words = tuple("".join(w) for w in itertools.product("01", repeat=n))
    return itertools.product(words, repeat=m)


def brute(rows):
    m, n = al.shape(rows)
    for k in range(min(m, n), -1, -1):
        for a in itertools.combinations(range(m), k):
            for b in itertools.combinations(range(n), k):
                if all(rows[i][j] == "1" for i, j in zip(a, b)):
                    return k


class Alignment(unittest.TestCase):
    def test_all_preimages(self):
        counts = ((2, 3, 4, 5), (3, 7, 14, 25), (4, 14, 42, 110))
        for m, n in itertools.product(range(1, 4), range(1, 5)):
            groups = {}
            for rows in matrices(m, n):
                signal = al.stream(rows)
                table = al.optimum(rows)
                self.assertEqual(table, al.scores(signal))
                self.assertEqual(table[-1][-1], brute(rows))
                groups.setdefault(signal, set()).add(rows)
            self.assertEqual(len(groups), counts[m-1][n-1])
            for signal in matrices(m, n):
                if signal not in groups:
                    with self.assertRaisesRegex(RuntimeError, "Inconsistent"):
                        al.choices(signal)
                    continue
                pattern = al.choices(signal)
                allowed = [tuple("".join(w) for w in itertools.product(
                    *("01" if b == "*" else b for b in r))) for r in pattern]
                self.assertEqual(set(itertools.product(*allowed)), groups[signal])
                minimum = al.supports(signal)
                self.assertEqual(al.stream(minimum), signal)
                self.assertEqual(minimum, tuple(al.binary(u > d for u, d in zip(after, before))
                                 for after, before in zip(signal, ("0"*n,)+signal)))
                pairs = al.trace(signal)
                self.assertEqual(len(pairs), signal[-1].count("1"))
                self.assertTrue(all(minimum[i][j] == "1" for i, j in pairs))
                self.assertTrue(all(i < k and j < l for (i, j), (k, l) in zip(pairs, pairs[1:])))

    def test_strings(self):
        for a, b, length in (("ABCBDAB", "BDCABA", 4), ("PINWHEEL", "TWINWHEELS", 7),
                             ("time", "time", 4), ("a", "bb", 0)):
            pairs = al.trace(al.stream(al.equality(a, b)))
            self.assertEqual(len(pairs), length)
            self.assertTrue(all(a[i] == b[j] for i, j in pairs))

    def test_union(self):
        self.assertEqual(al.union((("011", "110"), ("001",))), ("111", "001"))
        self.assertEqual(offer("101"), "0101")
        for groups in ((), ((),), (("11",), ("1",)), (("2",),), (("",),)):
            with self.assertRaises(RuntimeError):
                al.union(groups)

    def test_check(self):
        self.assertEqual(recover(("0",), ((352, 356),)), ())
        self.assertEqual(recover(("1",), ((357, 364),)), ((0, 0),))
        with self.assertRaisesRegex(RuntimeError, "timestamps"):
            recover(("1",), ((352, 356),))
        with self.assertRaisesRegex(RuntimeError, "Inconsistent"):
            recover(("00", "11"), ((360, 364), (369, 390)))

    def test_pin_intervals(self):
        rng = Random(441310)
        for m, n in itertools.product((1, 4, 7), (1, 2, 3, 31, 32, 33, 64, 128, 129)):
            length = FIRST+STEP*(n+2*m+8)
            rows = tuple(al.binary(rng.getrandbits(1) for _ in range(n)) for _ in range(m))
            table = al.optimum(rows)
            v = bytes([1])*length
            for i, row in enumerate(rows):
                t = FIRST+STEP*i
                x = source(t, row, length)
                g, w = released(t, bytes(1-(a & 1) for a in x), v, n+1)
                v, r = released(t+4, g, bytes(1-(a >> 1) for a in x), n+1)
                self.assertEqual((w, r), cut(table[i+1], table[i], row, t))
                self.assertEqual(r[-1]+4, t+STEP*(n+table[i+1][-1]+1))
                self.assertEqual(v[t+9:t+9+n*STEP:STEP],
                                 bytes(1-int(b) for b in al.stream(rows)[i]))


if __name__ == "__main__":
    unittest.main()
