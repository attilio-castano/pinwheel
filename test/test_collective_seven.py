"""Portable checks for the public ballot, including the deliberate timeout."""
from dataclasses import replace
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import parallel
from collective.seven import Election, PEERS, program, trials
from collective.seven_pins import TAG, decision, install
from streaming_transport import Code, Receipt


class Seven(unittest.TestCase):

    def test_words(self):
        # Literal encodings proved in SevenWord.lean.
        for yes, probe, word in ((False, False, 0x404c000000000039), (True, False, 0x404c000010400039),
                                 (False, True, 0x404c000000800039), (True, True, 0x404c000010c00039)):
            p = program(yes, probe=probe)
            self.assertEqual(p.words, (word, 2))
            self.assertEqual((p.idle_levels, p.idle_enabled), (0, 0))
        with self.assertRaises(ValueError):
            program(1)

    def test_masks(self):
        seen = set()
        for e in trials():
            live = tuple(e.act(e.sample) if i == e.fault else e.vote(i) for i in PEERS)
            self.assertEqual(e.check(), any(live[:3]) and any(live[3:]))
            seen.add((e.fault, live))
        self.assertEqual(len(seen), 1024)

    def test_script(self):
        q = Election(8, 0, "0000000001")
        self.assertTrue(q.check())
        for t in (-50, 0, 8, 10, 100):
            self.assertFalse(q.act(t))
        self.assertFalse(replace(q, low=7).check())
        self.assertTrue(replace(q, wave="1", low=256).check())
        a, b = install(q), install(replace(q, wave="0"))
        self.assertEqual(a.cold, 736)
        diff = [(k, x ^ y) for k, (x, y) in enumerate(zip(a.stimulus(), b.stimulus(), strict=True)) if x != y]
        self.assertEqual(diff, [(736+90+9, parallel.SINK)])

    def test_status(self):
        def status(flags):
            return Receipt(1, Code.ACCEPTED, tag=TAG, flags=flags, tx_free=2)
        for flags in (5, 13):
            log = [status(3), status(flags), status(flags), status(1)]
            self.assertEqual(decision(log), flags == 5)
            for edit in (dict(tag=0), dict(rx_valid=1), dict(tx_accepted=1), dict(flags=3),
                         dict(flags=flags ^ 8), dict(flags=17, code=Code.REJECTED)):
                with self.assertRaises(RuntimeError):
                    decision([log[0], replace(log[1], **edit), *log[2:]])

    def test_malformed(self):
        for edit in (dict(proposals=128), dict(fault=7), dict(wave="2"), dict(low=0), dict(probe=1)):
            with self.assertRaises(ValueError):
                replace(Election(0), **edit)
        for edit in (dict(late=1), dict(cross=True), dict(tries=36)):
            with self.assertRaises(RuntimeError):
                install(Election(0), **edit)


if __name__ == "__main__":
    unittest.main()
