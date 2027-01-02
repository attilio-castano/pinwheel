"""Check the clock code independently of the listener program and decoder."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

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

    def test_limits(self):
        for args in ((2, 3), (4, 3), (4, 10, 3, 24, True), (4, 10, 0), (4, 10, 3, False)):
            with self.assertRaises(RuntimeError):
                Reader(*args)
        for args in ((True,), (65,), (0, 33), (0, 0, 255), (64, 32, 840)):
            with self.assertRaises(RuntimeError):
                Trial("A128", 1, Reader(4, 16, 4, align=True), *args)


if __name__ == "__main__":
    unittest.main()
