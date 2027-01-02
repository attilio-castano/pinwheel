"""Compatibility of Flow with the pre-migration firmware at 080f4f93.

Run this same file from either revision with PYTHONPATH=scripts.
Include image and host details even if the final answer is insensitive.
The hashes deliberately cover a fixed corpus, not the entire language.
"""
from dataclasses import asdict
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys
import unittest

if __name__ != "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import echo, flow_date_cases as cases, fold, quiet, sensor_clock, seven, sni
from collective.dates import Date, first_free, probe
from collective.flow_date_install import install
from collective.flow_return_install import install as joined


def images():
    for mode, reader in product(("A128", "A64", "B32"), sensor_clock.READERS.values()):
        yield from sensor_clock.Trial(mode, 1, reader).images()
    for args in product((True, False), range(1, 257), (True, False), (1, 2, 255)):
        yield seven.program(*args)
    for n in range(1, 257):
        for tail, park in ((True, False), (False, True), (False, False)):
            yield echo.resident(n, tail=tail, park=park)
    for m, p in product((0, 2, 0x123456789abcdef0, 2**64-1), sorted(fold.TIMINGS)):
        yield from fold.Table(m, p).images()
    yield from map(quiet.request, range(12))
    yield from (quiet.clock(), quiet.vacancy(), quiet.reader())
    yield from map(quiet.responder, range(3))
    for k in range(16):
        yield quiet.question(k)[0]
    yield from map(quiet.column, product((0, 1), repeat=7))
    yield from map(sni.image, range(-2, 2))
    a, b = Date("a", 3), Date("b", 3)
    first = first_free(a, b)
    for term in (a, b, first, first_free(first, a, b), first_free(1, first)):
        yield from probe(term, at=1).images


def jobs():
    for bit in (0, 1):
        for src, s in (cases.exact(bit), cases.equal(0, bit), cases.equal(1, bit)):
            yield install(s, {}, source=src)
        for keep in (True, False):
            crew, reader = cases.duty(bit, keep=keep)
            yield joined(crew, *reader)
        for preload in (True, False):
            for s, values in ((cases.permutation(), cases.offers(bit)), (cases.colors(), {"x": 0, "y": bit+1})):
                yield install(s.quiet() if preload else s, values)


def signature(image):
    if hasattr(image, "compile"):
        image = image.compile()
    return image.words, asdict(image.source)


def build(job):
    frames = [[(t, request.packet, length) for t, request, length in p.frames] for p in job.plans]
    taps = [[[asdict(t) for t in line] for line in pair] for pair in job.wires]
    return list(map(signature, job.images)), frames, taps, job.periods, job.length


def digest(items):
    return sha256(json.dumps(items, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


class Compatibility(unittest.TestCase):
    def test_images(self):
        corpus = list(map(signature, images()))
        self.assertEqual(len(corpus), 4139)
        self.assertEqual(digest(corpus),
                         "9704e72c6baeca95dc82f3e28ef68556b3643a2e56c211395a09622eafe145a8")

    def test_installations(self):
        corpus = list(map(build, jobs()))
        self.assertEqual((len(corpus), sum(len(row[0]) for row in corpus)), (18, 914))
        self.assertEqual(digest(corpus),
                         "39af693555a002c2ae5a8bcbca227c01157212b8ff54db044219650d05f90146")


if __name__ == "__main__":
    unittest.main()
