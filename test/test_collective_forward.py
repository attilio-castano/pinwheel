"""What does a second listener cost in the two-contact model?"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import relay
from collective.echo import Roles, costs
from collective.seven import PEERS


def compare(roles, trials):
    """Evaluate each active receiver, then ask if *any* decoder works."""
    readings = [set(), set()]
    consistent = True
    for voters, proposed, first, extra in trials:
        if first:
            # Everyone who said no now has a last cell. Those who said yes
            # have left the stream. Some use a pulse, some hold low in idle.
            sinks = (voters & (~proposed | roles.pulse | roles.idle)) | extra
        else:
            sinks = (voters & roles.idle) | extra
        pair = bool(sinks & 7), bool(sinks & 120)
        readings[first].add(pair)
        final = voters if first and all(pair) else proposed if first else 0
        if final not in (0, voters):
            consistent = False
    return consistent, readings[0].isdisjoint(readings[1])


def actions():
    for j in PEERS:
        faulty = 1 << j
        voters = 127 ^ faulty
        for mask in range(128):
            if mask & faulty:
                continue
            for a, b in product((0, faulty), repeat=2):
                sinks = mask | a
                first = bool(sinks & 7 and sinks & 120)
                yield voters, mask, first, b


class Forward(unittest.TestCase):
    def test_roles(self):
        trials = tuple(actions())
        self.assertEqual(len(trials), 7*64*4)
        votes, public = Counter(), Counter()
        # Three parts of 729 assignments each, one per role at device 1.
        for first in range(3):
            for rest in product(range(3), repeat=6):
                mode = (first, *rest)
                roles = Roles(*(sum(1 << i for i in PEERS if mode[i] == v) for v in (1, 2)))
                agrees, recovers = compare(roles, trials)
                self.assertEqual(roles.agrees, agrees, roles)
                self.assertEqual(roles.publishes, agrees and recovers, roles)
                if agrees:
                    votes[roles.words] += 1
                    if recovers:
                        public[roles.words] += 1
        self.assertEqual((min(votes), min(public)), (14, 18))
        self.assertEqual(public, {18: 18, 19: 18, 20: 7, 21: 1})
        # Each bank of n has 3**n assignments except the all-release one
        # and the 2*n with a single echo or idle drive.
        self.assertEqual(sum(votes.values()), (27-1-6)*(81-1-8))

    def test_challenges(self):
        solutions = [Roles(p) for p in range(128) if Roles(p).publishes and Roles(p).words == 18]
        self.assertEqual(len(solutions), 18)
        for mode in product(range(3), repeat=7):
            roles = Roles(*(sum(1 << i for i in PEERS if mode[i] == v) for v in (1, 2)))
            a, b = relay.challenge(roles)
            self.assertFalse(a.check())
            self.assertTrue(b.check())
            self.assertEqual((a.fault, a.wave), (b.fault, b.wave))
            self.assertEqual(((a.proposals ^ b.proposals) & a.good).bit_count(), 1)
            cases = [(e.good, e.proposals, e.decision(), int(e.act(20)) << e.fault) for e in (a, b)]
            agree, recover = compare(roles, cases)
            self.assertEqual(agree, roles.agrees)
            self.assertEqual(agree and recover, roles.publishes)
            nearest = relay.repair(roles)
            self.assertIn(nearest, solutions)

            def edits(solution):
                return ((roles.pulse ^ solution.pulse) | roles.idle).bit_count()

            self.assertEqual(edits(nearest), min(map(edits, solutions)))

    def test_programs(self):
        for _, run, _ in costs():
            layout = run.job.roles
            self.assertEqual(layout.words, sum(len(im.words) for im in run.job.images[:7]))
            self.assertEqual(layout.idle, sum(run.job.images[i].idle_enabled << i for i in PEERS))
        for p, q in ((-1, 0), (0, 128), (1, 7), (True, 0)):
            with self.assertRaises(RuntimeError):
                Roles(p, q)
