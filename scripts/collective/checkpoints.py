"""Keep the first failed requirement and offer the surviving ports again.

All poll masks name listeners, starting at bit zero, independent of the
number of providers. The compiler never reads the sorted roster.
"""

from dataclasses import dataclass

from streaming_wire_cases import require

from .arbitration import PERIOD
from .duplex import Action, Tape
from .standings import (Balance, Contest, Query, listener_result, natural, provider_cost, word)


def rules(width, tests, fail_bits):
    """One checkpoint at the final contact of each row, inclusive of the fee.

    Tests are masks on the preceding width-1 bits. The terminal bit can
    carry independent data. A missed requirement pays its own bit once.
    """
    require(natural(width) and width >= 1 and word(fail_bits, len(tests)) and
            all(natural(m) and m.bit_length() < width for m in tests), "Invalid rule list")
    return tuple(Query(m << 1, int(bit), 1) for m, bit in zip(tests, fail_bits, strict=True))


def diagnose(width, tests):
    """Drive once per reached row. With one poll, relay hits minus load
    give the first failed index (1..k) or k+1 for a complete match.
    """
    qs = rules(width, tests, "0"*len(tests))
    return tuple(Query(q.test, 1 << (width-1), q.stop) for q in qs)


@dataclass(frozen=True)
class Poll:
    left: int
    right: int = 0
    select: int = 1

    def __post_init__(self):
        require(all(natural(v) for v in (self.left, self.right, self.select)) and
                self.select < 4 and not self.left & self.right, "Invalid or overlapping offers")

    @property
    def members(self):
        return self.left | self.right

    def action(self, start, backup=False):
        require(not backup or not self.right, "Conflicting use of B")
        late = (1 << start)-1 if backup else self.right << start
        return Action(self.left << start, late, 0, 0)

    def pairs(self, eligible):
        return int(bool(self.left & eligible)) + 2*int(bool(self.right & eligible))


@dataclass(frozen=True)
class Panel:
    contest: Contest
    polls: tuple
    policy: str = ""  # defaults to parity of the successful polls
    backup: bool = False  # dedicate B to surviving providers, even when ignored

    def __post_init__(self):
        c = self.contest
        require(isinstance(c, Contest) and c.covered and not c.policy,
                "Export needs a cover and replaces the count policy")
        require(type(self.polls) is tuple and all(isinstance(p, Poll) and
                p.members.bit_length() <= len(c.listeners) for p in self.polls),
                "Unknown listener")
        require(self.policy == "" or word(self.policy, len(self.polls)+1), "Invalid poll policy")
        require(type(self.backup) is bool and (not self.backup or all(not p.right for p in self.polls)),
                "The backup vote needs exclusive use of B")

    def choose(self, count):
        return int(self.policy[count]) if self.policy else count % 2

    def seal(self):
        """A surviving provider would receive extra detector credits.

        Permanently mute all remaining providers without charging them.
        The decision to include this slot uses only static dimensions.
        """
        c = self.contest
        start = len(c.providers)
        if self.backup or start <= c.rounds or not self.polls:
            return ()
        return (Action(1 << (start+len(c.listeners)), 0, (1 << start)-1, 0),)

    def tape(self):
        base = self.contest.tape()
        start = len(self.contest.providers)
        prefix = base.actions+self.seal()
        votes = tuple(p.action(start, self.backup) for p in self.polls)
        masks = (0,)*len(prefix) + tuple(p.select for p in self.polls)
        table = "0"*len(prefix) + "".join(str(self.choose(k)) for k in range(len(votes)+1))
        return Tape(base.teams, prefix+votes, masks, table)

    def check(self, tape, trace, lag=0):
        """Use sorted labels and per-question event positions as the oracle.

        Verify the two balances of every provider, listener and cover,
        even when the user only wants the single RX bit.
        """
        count = trace.check(tape, lag)
        c = self.contest
        d, k, m = c.width, c.rounds, len(self.polls)
        n = 1+k*(d+1)
        gap = len(self.seal())
        votes = tuple(trace.bus[t+4]+2*trace.bus[t+6] for t in range(0, tape.period, PERIOD))
        roster = sorted({p.key for p in c.providers if p.enabled}, reverse=True)
        winners = tuple(roster[:k])
        require(c.public(votes[:n]+(0,)) == winners, "Wrong winners before export")
        fees = tuple(listener_result(q, d, winners) for q in c.listeners)
        eligible = sum(int(r.passed) << j for j, r in enumerate(fees))
        spare = self.backup and len(roster) > k
        answers = tuple(p.pairs(eligible) | (2*spare) for p in self.polls)
        require(votes[n:] == (1,)*gap+answers+(0,), "Incorrect survivor votes")
        successes = sum(y & p.select == p.select for y, p in zip(answers, self.polls, strict=True))
        require(count == n+gap+successes and trace.answer == self.choose(successes), "Wrong policy")

        readings = tuple(Balance.read(tape, dates) for dates in trace.dates)
        ranks = []
        for i, p in enumerate(c.providers):
            r, u = provider_cost(p, d, winners)
            extra = m if self.backup and p.enabled and p.key not in winners else 0
            require(readings[i] == Balance(r+extra, u+extra), "Changed provider")
            ranks.append(p.read(readings[i]))
            require(ranks[-1] == p.expect(d, winners), "Wrong private rank")
        for j, r in enumerate(fees):
            extra = sum((p.members >> j) & 1 for p in self.polls) if r.passed else 0
            require(readings[len(ranks)+j] == Balance(1+r.paid+extra, 1+r.unspent+(gap+m)*r.passed),
                    "Wrong private checkpoint charges")
        require(readings[-1] == Balance(1+d*k+gap, n+gap+m), "Changed cover")
        return dict(winners=winners, ranks=tuple(ranks), fees=fees, eligible=eligible,
                    offers=answers, successes=successes)
