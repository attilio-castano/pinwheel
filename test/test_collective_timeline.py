"""The source clock starts on the accepting edge, including the former idle drive."""
from itertools import product
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import protocols, seven
from collective.bank import FIELDS, Trace
from collective.calendar import execute
from collective.flow import Every, Hold, Script, Wait
from collective.script_pins import check_recording, compare


class Timeline(unittest.TestCase):
    def test_prior_generation(self):
        # Successive I²C → SPI → JTAG. At +0 the next idle setting is
        # still in the image. It first reaches the pads at +1.
        spi = protocols.spi()
        ideal = spi.trace(64, bytes(1000), tx="0"*64)
        real = spi.trace(64, bytes(1000), tx="0"*64, ready={0: 247})
        self.assertEqual(real.drives[:3], ((0, ""), (1, "001"), (2, "000")))
        self.assertEqual(real.stalls, ((0, 235),))
        self.assertEqual((real.retained, ideal.retained), (834, 599))
        self.assertEqual(real.samples, tuple(range(249, 817, 9)))
        jtag = protocols.jtag().trace(65, bytes(1000), tx="0"*65, ready={0: 247}, before=spi.idle)
        self.assertEqual(jtag.drives[:3], ((0, "001"), (1, "000"), (2, "001")))
        self.assertEqual(jtag.stalls, ((0, 155),))
        self.assertEqual(jtag.retained, 853)

    def test_last_and_skipped(self):
        source = Script(Every(3, at=1, drive=("0", ""), last=("00", "-0")))
        first = source.trace(1)
        self.assertEqual(first.drives, ((0, ""), (2, "00"), (4, "-0"), (5, "00"), (6, "")))
        self.assertEqual(source.trace(2).drives,
                         ((0, ""), (2, "0"), (4, ""), (5, "0"), (6, "00"), (7, "-0"), (8, "00"), (9, "")))
        skipped = Script(Hold(4, "0", change=(2, "1")), *source.steps, fault=True).trace(0)
        self.assertEqual(skipped.outcome, "fault")
        self.assertEqual(tuple(skipped.pins()), ("", "", "0", "0", "1", "0", "0", ""))

    def test_stalled_open_drain(self):
        p = Script(Every(4, at=2, until="1", within=2, send=2, invert=True,
                         drain=True, sample=1, drive=("0", "")))
        r = p.trace(2, [0, 0, 0, 3, 0, 0, 0, 0, 0, 1], tx="10", ready={1: 9})
        self.assertEqual(r.stalls, ((1, 2),))
        self.assertEqual((r.hits, r.samples, r.rx, r.retained), ((3, 9), (3, 9), "10", 14))
        self.assertEqual(r.drives, ((0, ""), (2, "0"), (3, "0-0"), (4, "--0"), (7, "0"),
                                    (11, ""), (13, "0"), (14, "")))

    def test_budget_exhausted(self):
        # A match on the last test succeeds. The next bit then times
        # out. Preserve the first capture and never sample the miss.
        p = Script(Every(4, at=2, sample=1, until="0", within=2))
        r = p.trace(2, [3]*3+[2]+[3]*5)
        self.assertEqual((r.outcome, r.hits, r.rx, r.retained), ("timeout", (3,), "1", 11))
        with self.assertRaisesRegex(ValueError, r"at \+8"):
            p.trace(2, [3]*3+[2]+[3]*4)
        p = Script(Wait("-1", drive="0", within=2), *p.steps)
        self.assertEqual(p.trace(2, [0, 0]).retained, p.inspect(2).questions[0].first_fault)

    def test_guard_and_count(self):
        for guard, count in product((None, "0", "", "--"), range(3)):
            p = Script(Wait("1", within=2), Every(4, at=2, sample=0, until=guard,
                       within=2 if guard is not None else None))
            c = p.inspect(count)
            last = []
            for raw in product(range(2), repeat=12):
                r = execute(p, count, raw)
                if r.outcome == "completed":
                    last.append(r.retained)
                    self.assertEqual(tuple(int(b) for b in r.rx), tuple(raw[i] for i in r.samples))
            self.assertEqual((min(last), max(last)), (c.retained.earliest, c.retained.latest))

    def test_local_record(self):
        vote = seven.ballot(True)
        yes = vote.trace(1, [3]*9+[0])
        no = vote.trace(1, [3]*9+[1])
        self.assertEqual((yes.outcome, yes.retained, no.outcome, no.retained),
                         ("completed", 14, "timeout", 12))
        self.assertEqual(yes.rx, no.rx)
        self.assertEqual(yes.drives[1], no.drives[1])

    def test_pins(self):
        p = Script(Every(3, at=1, sample=0, drive=("0", "0")))
        run = p.trace(1, [3, 2])
        records = bytearray(8*FIELDS)
        records[14+FIELDS:14+6*FIELDS:FIELDS] = bytes([1])*5
        records[16+2*FIELDS:16+6*FIELDS:FIELDS] = bytes([1])*4
        tr = Trace(records, 1)
        compare("source", run, tr, "0")
        with self.assertRaisesRegex(RuntimeError, "Wrong RX"):
            compare("source", run, tr, "1")
        for index in (14, 15, 16):
            records[FIELDS+index] ^= 1
            with self.assertRaises(RuntimeError):
                compare("source", run, tr, "0")
            records[FIELDS+index] ^= 1

    def test_missing_program(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "pins.bin"
            path.write_bytes(b"")
            with self.assertRaisesRegex(RuntimeError, "Missing WRITE 0 for script 0"):
                check_recording(path, [protocols.uart()])
            self.assertFalse((path.parent / "pins-calendar.json").exists())
            self.assertEqual(path.read_bytes(), b"")

    def test_invalid(self):
        p = Script(Every(3, at=1, sample=0))
        for kw in (dict(tx="1"), dict(ready=[]), dict(ready={True: 1}), dict(before="01-a"),
                   dict(ready={1: 3}), dict(ready={0: -1}), dict(ready={0: 2.5})):
            with self.assertRaises(ValueError):
                p.trace(1, [0, 0], **kw)
        for raw in ((), [1, 4], [1, True]):
            with self.assertRaises(ValueError):
                p.trace(1, raw)
        with self.assertRaises(ValueError):
            Script(Every(3, at=1)).trace(1, ready={0: 4})
