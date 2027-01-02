"""Fingerprint physical TX streams at the four migrating callers.

The constants were computed against the pre-migration compilers at
04cd9b99. Each contribution has the port count, slot count and the
complete ordered stream on every port, including measurement and
payload. No dependence on a local checkout of the old sources.
"""

import sys
import unittest
from hashlib import sha256
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.admissions import Jobs
from collective.agreements import Edge, Offers
from collective.inhibition import Tape as Overlap
from collective.opportunities import IDLE, Bid, Need, Program, Round
from collective.opportunity_cases import cascade, mixed, small, tie
from collective.standings import Contest, Provider, Query


def admissions():
    for n in range(1, 5):
        for rows in product(*(range(1 << j) for j in range(n))):
            for inputs, extra in product(range(1 << n), range(2)):
                yield Jobs(rows, inputs).compile(bool(extra))


def pairs():
    for flags, eligible in product(range(64), range(16)):
        edges = tuple(Edge(j, j+1, bool(flags >> (2*j) & 1), bool(flags >> (2*j+1) & 1))
                      for j in range(3))
        yield Offers(4, edges, eligible).tape()


def standings():
    for d, n in product(range(3), range(4)):
        for x, y, enable in product(range(1 << d), range(1 << d), range(4)):
            providers = (Provider(x, bool(enable & 1)), Provider(y, bool(enable & 2)))
            yield Contest(d, n, providers, covered=False).tape()
            yield Contest(d, n, providers, ((Query(x, y),)*n,)).tape()


def opportunities():
    roles = (IDLE, Need(0), Need(1), Bid(0), Bid(1), Bid(2))
    for a, b, c, d in product(roles, repeat=4):
        jobs = (Round(2, (IDLE, a, b)), Round(2, (IDLE, c, d), True))
        yield Program((True, True, True), jobs, "10").tape()
    for panel in (mixed(), tie()):
        yield panel.tape()
    for _, case in small():
        yield case.program().tape()
    for enable in (False, True):
        yield cascade(enable).program().tape()


def fingerprint(tapes):
    h = sha256()
    count = bits = 0
    for t in tapes:
        h.update(f"{t.teams} {t.active}\n".encode())
        if isinstance(t, Overlap):
            parity = "".join(str(j % 2) for j in range(t.count, -1, -1))
            lines = (t.strobe, t.request, t.select, parity)
        else:
            lines = (t.strobe, t.marker, t.measure, t.table)
        for word in (*lines, *(t.private(i) for i in range(t.teams))):
            h.update((word+"\n").encode())
            bits += len(word)
        count += 1
    return count, bits, h.hexdigest()


class Callers(unittest.TestCase):
    def test_unchanged_streams(self):
        cases = (
            (admissions, 2196, 307610,
             "a60b66827fb87a75407b56e3bc2ea27b90e099c49f04dd75613da35f0bf363c7"),
            (pairs, 1024, 296960,
             "27c95774b4f32c94692ed809822bcdf9771911d203fcd87ca6b278e1cad084aa"),
            (standings, 672, 197040,
             "3430b0d0eb4714cccace6ee27c52d1dfbdad20e02dcd251f70534f5cac28de9e"),
            (opportunities, 1305, 2080523,
             "60cda7125062204e712061731bea6e16f8b797c2d721d408688d1e47866e1702"),
        )
        for make, count, bits, expected in cases:
            with self.subTest(caller=make.__name__):
                self.assertEqual(fingerprint(make()), (count, bits, expected))


if __name__ == "__main__":
    unittest.main()
