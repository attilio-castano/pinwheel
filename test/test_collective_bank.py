"""Portable checks of the cuts between simultaneous pin histories."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import bank
from collective.bank import FIELDS, Tap, Trace
from collective.clocked import Port, transaction
from collective.slots import Schedule


def fake(levels, samples):
    records = bytearray(FIELDS*(1+len(samples)))
    records[16::FIELDS] = bytes(levels)
    records[FIELDS+19::FIELDS] = bytes(samples)
    return Trace(records, 1)


class Bank(unittest.TestCase):
    def test_reference_binding(self):
        self.addCleanup(bank.build.cache_clear)
        with patch.object(bank.subprocess, "run") as run:
            for name in ("LIBRARY", "SAMPLER", "DECODER"):
                with self.subTest(name=name), patch.object(bank, name) as source:
                    bank.build.cache_clear()
                    source.read_bytes.side_effect = [b"a", b"b"]
                    with self.assertRaisesRegex(RuntimeError, "during build"):
                        bank.reference([])
                    source.read_bytes.side_effect = None
                    source.read_bytes.return_value = b"a"
                    run.return_value.stdout = b"rows"
                    self.assertEqual(bank.reference([])[1], b"rows")
                    run.reset_mock()
                    source.read_bytes.return_value = b"b"
                    with self.assertRaisesRegex(RuntimeError, "since build"):
                        bank.reference([])
                    run.assert_not_called()
                    source.read_bytes.side_effect = [b"a", b"b"]
                    with self.assertRaisesRegex(RuntimeError, "during evaluation"):
                        bank.reference([])
                    run.assert_called_once()

    def test_delay(self):
        a = fake([0, 1, 0, 1, 1], [3, 3, 1, 1])
        b = fake([4, 4, 0, 0, 4], [1, 0, 3, 2])
        wires = [((), (Tap(0, 0, 1), Tap(1, 2, 2))), ((Tap(0, 0),), (Tap(1, 2),))]
        bank.connected([a, b], wires)
        with self.assertRaisesRegex(RuntimeError, "Chip 0 clock 1"):
            bank.connected([a, b], [((), (Tap(0, 0),)), wires[1]])
        b.records[2*FIELDS+19] ^= 1
        with self.assertRaisesRegex(RuntimeError, "Chip 1 clock 1"):
            bank.connected([a, b], wires)
        b.records[15+FIELDS] = 4
        with self.assertRaisesRegex(RuntimeError, "Strong high"):
            bank.connected([a, b], wires)

    def test_invalid_wiring(self):
        tr = fake([0, 0], [3])
        for bad in [(-1, 1), (0, 3), (0, 1, -2), (0, False)]:
            with self.assertRaises(RuntimeError):
                Tap(*bad)
        with self.assertRaises(RuntimeError):
            bank.connected([tr], [((), (Tap(1, 0, 1),))])

    def test_compact_host(self):
        plan = Schedule(Port(3))
        bank.launch([plan], [65], 0)
        bank.supply(plan, 65537, 0, "1"*65, 4)
        bank.close(plan, 65537, 800)
        self.assertEqual([i for i, _, _ in plan.frames], [0, 245, 497, 800])
        host = bank.encode(plan, plan.end)
        pins = [ord(x)-48 for x in host]
        self.assertEqual(pins[493:497], [32]*4)
        for start, req, count in plan.frames:
            self.assertEqual([dict(csn=x>>5, sck=x>>4 & 1, mosi=x & 15)
                              for x in pins[start:start+count]], transaction(req))
        with self.assertRaises(RuntimeError):
            bank.encode(plan, plan.end-1)
        with self.assertRaises(RuntimeError):
            bank.close(plan, 65537, 1200, 65)

    def test_split(self):
        size = 1+245*3
        specs = [dict(words=(0, 2))]*2
        pre = bytes(FIELDS*size)*2
        raw = pre+b"".join(bytes([i])*FIELDS for i in (1, 2, 3, 4))
        records, starts = bank.split(specs, 2, raw)
        a, b = map(Trace, records, starts)
        self.assertEqual((a.start, b.start), (size, size))
        self.assertEqual(list(a.column(16, True)), [0, 1])
        self.assertEqual(list(b.column(19)), [2, 4])
        with self.assertRaises(RuntimeError):
            bank.split(specs, 2, raw[:-1])

    def test_unequal_uploads(self):
        short, long = (0, 2), (0, 0, 2)
        a, b = 736, 981
        for joined, sizes in ((True, [b, b]), (False, [a, b])):
            specs = [dict(words=v, joined=joined) for v in (short, long)]
            body = bytes([7])*FIELDS + bytes([11])*FIELDS
            raw = bytes(FIELDS*sum(sizes)) + body
            records, starts = bank.split(specs, 1, raw)
            self.assertEqual(starts, sizes)
            self.assertEqual([list(Trace(r, s).column(19)) for r, s in zip(records, starts)],
                             [[7], [11]])
            with self.assertRaises(RuntimeError):
                bank.split(specs, 1, raw[:-FIELDS])
        specs[0]["joined"] = True
        with self.assertRaisesRegex(RuntimeError, "boot mode"):
            bank.split(specs, 1, raw)

    def test_held_pins(self):
        a = fake([0, 1, 1, 0, 1, 1, 0], [3, 3, 2, 2, 3, 3])
        b = fake([0, 1, 0, 1], [2, 3, 2])
        wires = [((Tap(1, 0),), ()), ((Tap(0, 0),), ())]
        bank.connected([a, b], wires, [1, 2])
        with self.assertRaisesRegex(RuntimeError, "Clock mismatch"):
            bank.connected([a, b], wires)
        with self.assertRaisesRegex(RuntimeError, "Chip 0 clock 2"):
            bank.connected([a, b], [((Tap(1, 0, 1),), ()), wires[1]], [1, 2])
        b.records[FIELDS+19] ^= 1
        with self.assertRaisesRegex(RuntimeError, "Chip 1 clock 0"):
            bank.connected([a, b], wires, [1, 2])

    def test_dividers(self):
        specs = [dict(words=(0, 2))]*3
        pre = bytes(FIELDS*(1+245*3))*3
        raw = pre+b"".join(bytes([i])*FIELDS for i in range(11))
        records, starts = bank.split(specs, 6, raw, [1, 2, 3])
        a, b, c = map(Trace, records, starts)
        self.assertEqual(list(a.column(19)), [0, 1, 3, 5, 7, 8])
        self.assertEqual(list(b.column(19)), [2, 6, 9])
        self.assertEqual(list(c.column(19)), [4, 10])
        with self.assertRaises(RuntimeError):
            bank.split(specs, 6, raw[:-1], [1, 2, 3])
