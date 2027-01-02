"""All examples use the real uploader and wire planner. These tests do not need Icarus."""
from dataclasses import replace
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import showcase
from collective.flow_date_cases import duty, last
from collective.flow_return_install import install
from streaming_transport import decode_request


class Demonstration(unittest.TestCase):
    def test_preserve_previous_programs(self):
        for bit, masks in enumerate(showcase.REPAIRS):
            crew, reader = duty(bit)
            expected = install(crew, *reader, last(crew, 0))
            self.assertEqual(showcase.repair(*masks), expected)
            _, _, row = showcase.predict(masks, expected)
            self.assertEqual(row["matches"], [537+24*bit, 824+12*bit])
            self.assertEqual(row["sample"], 883-4*bit)
            self.assertEqual(row["answer"], 1-bit)

    def test_ordinary_edit(self):
        base, edit = (showcase.repair(*m) for m in showcase.REPAIRS)
        change, = showcase.changes(base, edit)
        self.assertEqual((change["port"], change["at"]), (2, 607))
        x, y = [int(change[k], 16) for k in ("before", "after")]
        self.assertNotEqual(x & 65535, y & 65535)
        self.assertEqual(decode_request(x).logical ^ decode_request(y).logical, 1 << 61)
        with self.assertRaises(RuntimeError):
            showcase.changes(base, replace(edit, periods=edit.periods[::-1]))
        first = edit.plans[2]
        t, r, n = first.frames[1]
        first.frames[1] = t+1, r, n
        with self.assertRaises(RuntimeError):
            showcase.changes(base, edit)

    def test_blank_and_extreme_edits(self):
        for masks, indices in [((0, 0, 1), (0, 0)), ((63, 63, 8), (6, 3)), ((1, 0, 8), (1, 3))]:
            installed = showcase.repair(*masks)
            _, _, row = showcase.predict(masks, installed)
            self.assertEqual(row["choices"], indices)
            self.assertEqual(row["answer"], 1)
            self.assertEqual(installed.budget()["service"], 92993)

    def test_same_actions(self):
        ready, short = [q.install() for q, _ in showcase.ballots() if q.style == "resident" and not q.listen]
        self.assertEqual(ready.action, short.action)
        self.assertEqual(ready.job.wires, short.job.wires)
        self.assertEqual(ready.job.plans, short.job.plans)
        self.assertNotEqual(ready.job.images, short.job.images)
        self.assertEqual(set(i-90 for i, x in enumerate(ready.action) if x), {2, 3})

    def test_bad_voter(self):
        for args in (dict(style="other"), dict(style="simple", listen=True),
                     dict(fault=9), dict(late=4), dict(lag=13), dict(wave="1x")):
            with self.assertRaises((ValueError, RuntimeError)):
                showcase.Ballot(**args).install()
