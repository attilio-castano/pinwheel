"""Two starting times. Test the exact pulse, skew and guard boundaries."""
from itertools import chain
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.aperture import Window, examples, disturbances
from streaming_ready_compile import validate_image
from streaming_transport import Opcode, command


class Aperture(unittest.TestCase):
    def test_two_histories(self):
        # A fault can help a single yes for one tick only. Vary that
        # tick, then try unanimous yes at the two extreme delays.
        comparisons = 0
        for low in (1, 3):
            for high in range(1, 5):
                for budget in (*range(1, 15), None):
                    w = Window(budget, high, low)
                    validate_image(w.image())
                    for d in range(5):
                        for e in range(d, 6):
                            start = 3+low
                            early = set(range(start+d, start+d+high))
                            late = set(range(start+e, start+e+high))

                            def accepts(vote, times):
                                raw = bytes(0 if i in times else 3 for i in range(32))
                                return w.inspect(raw, vote)[0]

                            unanimous = accepts(True, early & late)
                            splits = [t for t in early | late if
                                      accepts(True, {t}) != accepts(False, {t})]
                            self.assertEqual(w.safe(d, e), unanimous and not splits,
                                             (w, d, e, splits))
                            comparisons += 1+len(early | late)
        self.assertEqual(comparisons, 11550)

    def test_resident_images(self):
        for _, run, expect in chain(examples(), disturbances()):
            job = run.job
            self.assertEqual(len(job.rounds), len(expect))
            self.assertEqual(job.images, (job.window.image(),)*7)
            for i, plan in enumerate(job.plans):
                self.assertEqual(plan.end, job.length)
                size = 3 if job.window.budget is None else 4
                for (_, req, _), e in zip(plan.frames[::size], job.rounds, strict=True):
                    self.assertEqual(req, command(req.sequence, Opcode.START, expected_generation=1,
                                                  bit_count=int(e.vote(i))))
            self.assertEqual(len(run.action), job.length)

    def test_encoding_and_timings(self):
        four = Window()
        self.assertEqual(four.image().words, (0x10000001, 0x010c000000000004, 2))
        self.assertEqual(Window(None).image().words, (0x10000001, 0xc000000000004, 2))
        for vote in (False, True):
            self.assertEqual(four.inspect(b"\3"*4 + b"\0\3", vote), (True, 4, 8))
            self.assertEqual(four.inspect(b"\3"*12, vote), (False, None, 10 if vote else 7))
            self.assertEqual(Window(None).inspect(b"\3"*12, vote), (False, None, None))
