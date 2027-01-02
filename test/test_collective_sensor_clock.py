"""Check the clock code independently of the listener program and decoder."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.demo_clock import parse_reader
from collective.sensor_clock import READ, READERS, Reader, Trial
from streaming_ready_compile import decode


SIGNALS = {"odd": "111", "even": "11111", "B32": "111111110000111",
           "A64": "111111110000111111110000111"}


def words(signal, times, errors):
    return {"".join(signal[t-i] if i <= t < i+len(signal) else "0"
                    for t, i in zip(times, error, strict=True)) for error in errors}


def decodable(times, lag, *, independent=False):
    n = len(times)
    errors = (list(product(range(lag+1), repeat=n)) if independent
              else [[d]*n for d in range(lag+1)])
    seen = set()
    for wave in SIGNALS.values():
        options = words(wave, times, errors)
        if seen.intersection(options):
            return False
        seen.update(options)
    return True


class Clock(unittest.TestCase):
    def test_regular(self):
        def accepted(n, lag, independent=False):
            return {(s, p) for s in range(28) for p in range(1, 29)
                    if decodable([s+i*p for i in range(n)], lag, independent=independent)}
        self.assertEqual(accepted(3, 0), {(3, 11), (4, 10)})
        self.assertEqual(accepted(3, 1), set())
        self.assertEqual(accepted(4, 1), {(4, 4), (4, 5)})
        self.assertEqual(accepted(4, 1, True), {(4, 5)})
        self.assertTrue(decodable([4, 7, 17], 1, independent=True))
        self.assertTrue(decodable([1, 4, 5, 7, 17], 2))
        self.assertEqual(accepted(16, 2), set())
        self.assertEqual(accepted(17, 2), {(1, 1)})

    def test_programs(self):
        for name, reader in READERS.items():
            rows = [decode(w) for w in reader.program().words]
            self.assertEqual(len(rows), {"full": 3, "wait": 5}.get(name, 4))
            self.assertEqual(rows[0].operation, "drive_wait")
            if reader.align:
                self.assertEqual(rows[2], rows[0])
            if not reader.prefix:
                self.assertEqual(rows[1].cell.low_cycles, 233 if reader.align else 237)
            low = rows[-2].cell.low_cycles
            high = rows[-2].cell.high_cycles
            self.assertEqual((low+2, low+high+1), (reader.first, reader.stride))
            for label, wave in SIGNALS.items():
                word, = words(wave, reader.positions[reader.prefix:], [[0]*reader.samples])
                self.assertEqual(reader.decode("1"*reader.prefix + word), label)

    def test_shift(self):
        readings = (("A128", -17), ("A128", -18), ("B32", 0), ("A64", 0))
        for name, extra, expected in (
                ("three", 1, ["odd", "even", "B32", "B32"]),
                ("four", 2, ["even", "even", "ambiguous", "ambiguous"]),
                ("wait", 64, list(SIGNALS))):
            reader = READERS[name]
            decoded = []
            for mode, x in readings:
                test = Trial(mode, x, reader, extra, 32, 840)
                error = 840+4+240+32+extra-test.origin
                word, = words(SIGNALS[test.label], reader.positions, [[error]*reader.count])
                decoded.append(reader.decode(word))
                plans = test.plans(test.images())
                for plan in plans:
                    self.assertEqual([t for t, _, _ in plan.frames], [0, READ, READ+248, READ+496])
            self.assertEqual(decoded, expected)

    def test_basis(self):
        # Independent literal waveforms, including periods beyond the UI range.
        starts = set()
        for first in range(3, 18):
            for period in range(first, 28):
                for count in (1, 2, 3, 4, 5, 6, 8, 32):
                    r = Reader(first, period, count)
                    ts = r.positions
                    collision = r.collision()
                    self.assertIsNotNone(collision)
                    d = collision["j"]
                    self.assertEqual(d, next(i for i in range(3) if not decodable(ts, i)))
                    for x, i in (("a", "i"), ("b", "j")):
                        word, = words(SIGNALS[collision[x]], ts, [[collision[i]]*count])
                        self.assertEqual(collision["word"], word)
                    if d and not decodable(ts[:-1], 0):
                        starts.add((first, period, count))
                    for label, wave in SIGNALS.items():
                        for i in range(d):
                            bits, = words(wave, ts, [[i]*count])
                            result = r.rate(bits, i)
                            self.assertTrue(result["covered"])
                            self.assertEqual(result["answer"], label)
        self.assertEqual(starts, {(3, 3, 5), (3, 4, 4), (4, 4, 4), (3, 5, 4),
                                  (4, 5, 4), (4, 10, 3), (3, 11, 3)})

    def test_fastest(self):
        for d in range(65):
            r = Reader.fastest(d)
            self.assertEqual(len(r.program().words), 4 + int(d > 1))
            self.assertEqual(5+r.samples*r.stride+int(r.align)*d, d+20)
            for label, signal in SIGNALS.items():
                for i in {0, d}:
                    bits, = words(signal, r.positions, [[0 if r.align else i]*r.samples])
                    result = r.rate(bits, i)
                    self.assertEqual((result["covered"], result["answer"]), (True, label))
        one = Reader.fastest(1)
        for bits, expected in (("1100", "B32"), ("1101", "A64")):
            self.assertEqual(one.decode(bits), "ambiguous")
            self.assertEqual(one.rate(bits, 1)["answer"], expected)
        self.assertFalse(one.rate("1101", 2)["covered"])

    def test_boundary(self):
        Reader(258, 513, 1).program()
        r = Reader(10, 10, 8, prefix=24)
        self.assertEqual(r.pattern("odd", 0), "1"*24+"0"*8)
        self.assertEqual(r.pattern("odd", 1), "1"*23+"0"*9)
        self.assertEqual(r.rate("1"*24+"0"*8, 0)["margin"], "blind")
        r = Reader(4, 4, 32)
        Trial("A64", 0, r, 1, 32, 831)
        with self.assertRaises(RuntimeError):
            Trial("A64", 0, r, 1, 32, 832)
        for extra in (-1, True, 1.25):
            with self.assertRaises(RuntimeError):
                Reader.fastest(extra)
        for bits in ("", "110", "1"*33, "1"*31+"x"):
            with self.assertRaises(RuntimeError):
                r.read_code(bits)

    def test_edits(self):
        for name, r in READERS.items():
            self.assertEqual(parse_reader(name), r)
        for name, r in (("4/4/32", Reader(4, 4, 32)), ("3/3/5/wait", Reader.fastest(20)),
                        ("4/10/3/full", READERS["full"]), ("fast/0", Reader.fastest(0)),
                        ("fast/1", Reader.fastest(1)), ("fast/64", Reader.fastest(64))):
            self.assertEqual(parse_reader(name), r)
        for bad in ("", "/", "fast", "fast/-1", "fast/65", "4/4/3/", "4/3/1", "4/4/33",
                    "4/4/3/full", "4/10/9/full", "4/4/3/wait/full", "4/10/3\n"):
            with self.assertRaises(RuntimeError):
                parse_reader(bad)

    def test_limits(self):
        for args in ((259, 259), (3, 259), (4, 4, 33), (4, 10, 9, 24),
                     (2, 3), (4, 3), (4, 10, 3, 24, True), (4, 10, 0), (4, 10, 3, False)):
            with self.assertRaises(RuntimeError):
                Reader(*args)
        for args in ((True,), (65,), (0, 33), (0, 0, 255), (64, 32, 840)):
            with self.assertRaises(RuntimeError):
                Trial("A128", 1, Reader(4, 16, 4, align=True), *args)


if __name__ == "__main__":
    unittest.main()
