from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.admissions import Jobs
from collective.flow_cover import Pair
from collective.flow_date_cases import shifts
from collective.flow_date_rivals import Directory, check


class Rival(unittest.TestCase):
    def test_duty(self):
        book = Directory(3, (3, 0, 6, 7, 4, 2, 0))
        for bit in range(2):
            self.assertEqual(check(shifts(bit), book, 1).choices(), (2+2*bit, 1+bit))

    def test_small(self):
        for k, masks, target in product(range(3), product(range(4), repeat=3), range(3)):
            a = Jobs((0, 0), (1 << k)-1)
            p = Pair(a, Jobs((0, 1), 0))
            d = Directory(2, masks)
            expected = next((i for i in range(2) if masks[k] >> i & 1), 2)
            self.assertEqual(check(p, d, target).choices(), (k, expected))
