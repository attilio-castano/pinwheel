"""One Flow source. Reject a changed policy even if it would be unobserved."""
from dataclasses import replace
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import flow_layout as f, quiet, quiet_trials, showcase
from collective.admissions import Jobs
from collective.flow import Program
from collective.flow_date_cases import forward
from collective.flow_return import Directory, Handoff, Window


class Layout(unittest.TestCase):
    def test_compiles(self):
        for name, masks, book, lag in quiet_trials.cases():
            with self.subTest(name=name):
                program = f.source(*masks, book)
                self.assertEqual(f.unpack(*program), (*masks, book))
                self.assertEqual(f.install(*program, lag=lag), quiet.install(*masks, book, lag=lag))
        for masks in showcase.REPAIRS:
            program = f.source(*masks, showcase.BOOK)
            for layout in ("public", "flow"):
                self.assertEqual(f.install(*program, layout=layout),
                                 showcase.repair(*masks, public=layout == "public"))

    def test_no_lookup_in_quiet(self):
        with (patch.object(Handoff, "choices", side_effect=AssertionError),
              patch.object(Jobs, "schedule", side_effect=AssertionError),
              patch.object(Program, "report", side_effect=AssertionError),
              patch.object(Directory, "specialize", side_effect=AssertionError)):
            fixed = f.install(*f.source(49, 62, 2, showcase.BOOK))
        self.assertEqual(fixed.budget()["words"], 91)

    def test_reject(self):
        crew, p, policy = f.source(49, 62, 2, showcase.BOOK)
        window = replace(crew, window=Window(8, 13))
        keep = showcase.BOOK.choose(forward(showcase.providers(49, 62), keep=True))
        last = replace(p.slots[-1], sample=1)
        changed = Program(p.sites, p.slots[:-1]+(last,))
        for case in ((window, p, policy), (keep, p, policy), (crew, p, "00000"),
                     (crew, changed, policy), (crew.prior, p, policy)):
            for layout in ("quiet", "public"):
                with self.assertRaises(RuntimeError):
                    f.install(*case, layout=layout)
        with self.assertRaises(RuntimeError):
            f.install(crew, p, policy, layout="flow", lag=2)
        with self.assertRaises(RuntimeError):
            f.install(crew, p, policy, layout="unknown")


if __name__ == "__main__":
    unittest.main()
