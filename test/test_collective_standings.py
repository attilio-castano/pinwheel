import sys
import unittest
from dataclasses import replace
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.assignment import Count, Plan, encode
from collective.duplex_raw import simulate
from collective.standing_cases import monitored, small, trio
from collective.standing_trials import broken, invoice, masks, plans, slots
from collective.standings import Balance, Contest, Provider, Query


class Standings(unittest.TestCase):
    def test_rosters(self):
        self.assertEqual(slots(2)["runs"], 80)
        for d, k in product(range(3), range(4)):
            m = 1 << d
            for present in range(1 << m):
                providers = tuple(Provider(x, bool(present >> x & 1), truth="".join(word))
                                  for x in range(m) for word in product("01", repeat=k+1))
                q = Contest(d, k, providers, policy="1"+"0"*k)
                t = q.tape()
                seq = tuple(t.run())
                order = tuple(x for x in reversed(range(m)) if present >> x & 1)[:k]
                self.assertEqual(t.table[t.total(seq)], str(int(not order)))
                for i, p in enumerate(providers):
                    self.assertEqual(p.read(invoice(seq, i)), p.expect(d, order))

    def test_changing_marks(self):
        # Every possible pattern for a particular member, with no schedule
        # restrictions. Group rosters with identical clock observations.
        for x in range(4):
            seen = {}
            for present in range(16):
                if not present >> x & 1:
                    continue
                c = Contest(2, 3, tuple(Provider(i, bool(present >> i & 1), 2) for i in range(4)))
                t = c.tape()
                toggles = [j for j, a in enumerate(t.actions) if a.e >> x & 1]
                winners = tuple(y for y in reversed(range(4)) if present >> y & 1)[:3]
                signature = tuple(Provider(x, prefix=h).expect(2, winners) for h in range(3))
                values = []
                for choice in product((False, True), repeat=len(toggles)):
                    actions = list(t.actions)
                    for j, use in zip(toggles, choice, strict=True):
                        if use:
                            actions[j] = replace(actions[j], a=actions[j].a ^ 1 << x)
                    seq = tuple(replace(t, actions=tuple(actions)).run())
                    self.assertEqual(c.public(tuple(s.answer for s in seq)), winners)
                    values.append(invoice(seq, x))
                self.assertEqual(seen.setdefault(signature, tuple(values)), tuple(values))
            self.assertEqual(len(seen), len(set(seen.values())))

    def test_independent(self):
        self.assertEqual(plans(3, 3)["assignments"], 8400)
        self.assertEqual(masks(3)["votes"], 584)

    def test_monitors(self):
        for name, case in small():
            with self.subTest(name=name):
                t = case.contest.tape()
                case.check(t, simulate(t))
        base = trio()
        t = base.contest.tape()
        raw = simulate(t)
        a = base.check(t, raw)
        self.assertEqual(a["ranks"], (3, 1, 2, 0))
        self.assertEqual(a["invoices"][:2], ((8, 10), (9, 10)))
        self.assertEqual(a["results"], ((2, 1, 3), (1, 0, 1), 1))
        for edit, i in (("drive", 4), ("test", 6)):
            other = trio(edit)
            u = other.contest.tape()
            changed = simulate(u)
            other.check(u, changed)
            self.assertEqual(changed.bus, raw.bus)
            self.assertEqual(changed.hits, raw.hits)
            self.assertEqual([j for j, (x, y) in enumerate(zip(changed.dates, raw.dates, strict=True))
                              if x != y], [i])
            self.assertEqual(sum(x != y for x, y in zip(t.private(i), u.private(i), strict=True)), 1)

    def test_faults(self):
        for name, t, u in broken():
            with self.subTest(name=name):
                a = simulate(t)
                b = simulate(u)
                if name == "retire":
                    self.assertEqual(a.check(t), b.check(u))
                    self.assertNotEqual(a.dates[4], b.dates[4])
                else:
                    self.assertNotEqual(a.check(t), b.check(u))

    def test_interfaces(self):
        cases = (lambda: Contest(1, 1, (Provider(2),)),
                 lambda: Contest(1, 1, (Provider(0, 0),)),
                 lambda: Contest(1, 2, (Provider(0, truth="11"),)),
                 lambda: Contest(1, 2, (Provider(0, prefix=1, truth="110"),)),
                 lambda: Contest(1, 2, (Provider(0),), covered=False, listeners=((),)),
                 lambda: Contest(0, 0, (), covered=False),
                 lambda: Contest(1, 1, (), ((Query(2, 0),),)),
                 lambda: Contest(1, 1, (), ((Query(0, 1),),), "0x"),
                 lambda: Contest(3, 5000, (Provider(0),)),
                 lambda: encode(4, 2, 2, 4),
                 lambda: encode(4, 2, 5, 2),
                 lambda: Plan(2, (2, 1)),
                 lambda: Count(1, 0, (0,)),
                 lambda: Count(2, 1, (4,)),
                 lambda: monitored(3, 1, (Provider(0),), Plan(3, (2,))),
                 lambda: Balance.read(trio().contest.tape(), (281, 399)))
        for i, invalid in enumerate(cases):
            with self.subTest(i=i), self.assertRaises(RuntimeError):
                invalid()


if __name__ == "__main__":
    unittest.main()
