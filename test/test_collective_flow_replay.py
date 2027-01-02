"""Negative controls for the full TX comparison. No Lean subprocess in the unit gate."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.flow_replay import FAMILIES, SHARED, Spec, compare


def mirror(tape):
    return dict(active=tape.active, locals=[tape.private(i) for i in range(tape.teams)],
                **{k: getattr(tape, k) for k in SHARED})


def toggle(s, i):
    return s[:i]+str(1-int(s[i]))+s[i+1:]


class CrossCheck(unittest.TestCase):
    def test_all_modes_same_answer(self):
        for name in FAMILIES:
            for x in range(4):
                s = Spec(name, 2, 1, x, x % 2, (2, 2, 0, 1))
                c = s.check(s.build())
                self.assertEqual(compare(c, mirror(c)), (8*c.active+13)*c.teams+21*c.active+26)

    def test_mutations_including_tail(self):
        s = Spec("fixed", 2, 0, 3, 0, (3, 1, 2, 0))
        c = s.check(s.build())
        for name in SHARED:
            for idx in (0, len(getattr(c, name))-1):
                d = mirror(c)
                d[name] = toggle(d[name], idx)
                with self.assertRaisesRegex(RuntimeError, name+" TX cell"):
                    compare(c, d)
        d = mirror(c)
        d["locals"].reverse()
        with self.assertRaisesRegex(RuntimeError, "site 0 TX"):
            compare(c, d)
        d = mirror(c)
        d["locals"][1] = d["locals"][1][:-1]
        with self.assertRaisesRegex(RuntimeError, "site 1 length"):
            compare(c, d)
        d = mirror(c)
        d["stowaway"] = "0"
        with self.assertRaisesRegex(RuntimeError, "Layout"):
            compare(c, d)

    def test_bad_request_or_semantics(self):
        for args in (("unknown", 1, 0, 1, 0, (0, 1)), ("clock", 1, 2, 1, 0, (0, 1)),
                     ("core", 2, 1, 0, 0, (1, 5, 3, 2)), ("slice", 2, 0, 0, 2, (3,)*4)):
            with self.assertRaises(RuntimeError):
                Spec(*args)
        same_bit = Spec("trio", 2, 0, 0, 0, (1,)*4)
        with self.assertRaisesRegex(RuntimeError, "Register mismatch"):
            same_bit.check(Spec("trio", 2, 0, 0, 0, (3,)*4).build())
        with self.assertRaisesRegex(RuntimeError, "Sample mismatch"):
            same_bit.check(Spec("trio", 2, 0, 0, 1, (1,)*4).build())
