"""Input descriptions for both compilers and the connected pin trials.

The Lean request carries a tree of alternatives, calendars or a queue.
It contains no commands, grant masks, expected answers or TX strings.
Run from the root with PYTHONPATH=scripts python3.12 -B -m collective.flow_examples small
or use the 'large', 'queue', 'trees' and 'timing' partitions.
"""
from dataclasses import asdict, dataclass
from itertools import product
import json
from random import Random

from streaming_wire_cases import require

from . import flow_capture as capture
from .flow import Holds
from .flow_binary import Clock
from .flow_choice import Rule, banks, block
from .flow_pins import chain_cases, path
from .flow_register import mask, validate
from .flow_repair import Queue
from .flow_replay import verify
from .flow_route import handoff
from .flow_silence import Calendar, Date, addresses, invite, meeting, recover
from .flow_stage import direct, equip, repair


def tokens(q):
    if not q.children:
        return (q.n+1,)
    a, b = q.children
    return tokens(a)+tokens(b)+(int(q.exclusive),)


@dataclass(frozen=True)
class Interaction:
    family: str
    n: int
    bit: int = 0
    wait: int = 0
    x: int = 0
    agenda: tuple[Calendar, ...] = ()
    fields: tuple = ()
    tree: Rule | None = None
    queue: Queue | None = None
    values: tuple = ()
    phases: tuple = ()

    def request(self):
        return dict(asdict(self), tree=tokens(self.tree) if self.tree else ())

    def build(self):
        n, q = self.n, self.queue
        if self.family == "delay":
            require(n == 1 and self.bit in (0, 1), "One timing bit")
            return capture.delayed(bool(self.bit), self.wait).program
        if self.family == "capture":
            require(n == len(self.phases), "Wrong phase count")
            return capture.session(self.phases, self.wait).program
        if self.family == "meeting":
            require(self.tree.n == n and self.agenda, "Need a tree and calendars")
            first, *rest = self.agenda
            s = meeting(self.tree, self.x, self.fields, first)
            for c in rest:
                s = s.unmetered() + recover(n) + c.scan()
            return s.program
        require(q and q.n == n, "Need a matching queue")
        if self.family == "repair":
            return q.program(sample=self.bit)
        if self.family == "appointment":
            c, = self.agenda
            return (repair(q) + c.scan()).program
        require(self.family == "chain" and 0 <= self.bit < n, "Unknown chain")
        validate(n, self.values)
        bank = Clock(n)
        suffix = bank.table(self.values, frames=bank.limit) + bank.observe(1 << self.bit)
        p = (repair(q) + equip(direct(suffix))).program
        require(p == handoff(q.program(), range(n), self.values, self.bit), "Old lowering differs")
        return p

    @property
    def policy(self):
        if self.family == "capture":
            return "1"
        return "01" if self.family in ("delay", "repair") else "10"

    def decisions(self):
        """Reference final register, response and (team, date, result) triples."""
        n, q = self.n, self.queue
        if self.family == "delay":
            return Holds(2*self.bit), self.bit, ()
        if self.family == "capture":
            return Holds(mask(3*n) ^ capture.encode(self.phases)), 1, ()
        if self.family == "meeting":
            x = self.x
            for enabled, members in self.fields:
                if enabled:
                    x &= ~members
            x = self.tree.select(x)
        else:
            x = q.reference()[1]
            if self.family in ("chain", "repair"):
                if self.family == "chain":
                    x = self.values[x]
                return Holds(mask(n) ^ x), x >> self.bit & 1, ()
        dates = []
        for c in self.agenda:
            j, y = c.pick(x)
            dates.append((x, j, y))
            x = y
        return Holds(mask(n+1) ^ x), int(j < len(c.dates)), tuple(dates)

    def check(self, p):
        holds, answer, dates = self.decisions()
        r = p.report()
        require(r.finish == holds and p.questions+1 == len(self.policy)
                and int(self.policy[r.count]) == answer, "Final register or reply differs")
        end = len(p.slots)
        state = (r.start,)+tuple(z for _, _, z in p.events()) if dates else ()
        for c, (x, j, y) in reversed(tuple(zip(self.agenda, dates, strict=True))):
            start = end-len(c.dates)-2
            votes = r.votes[start:end]
            require(start >= 0 and state[start] == Holds(mask(self.n) ^ x) and
                    state[end] == Holds(mask(self.n+1) ^ y), "Calendar boundary mismatch")
            require([k for k, b in enumerate(votes) if b & 1] == [j+1], "Wrong response date")
            end = start-3
        return p.split(self.policy)


def delay(bit, wait):
    return Interaction("delay", 1, bit, wait)


def twice(bit):
    # Both first scans succeed. The second appointment needs job 2 absent.
    a = Calendar(8, (Date(True, bit, 1), Date(True, 0, 4), Date(False, 4, 0)))
    b = Calendar(8, (Date(True, 4, 1),), 4)
    return Interaction("meeting", 8, x=255, tree=banks(2, 2, 2), agenda=(a, b))


def large(bit):
    # Four active voters. The other calendar rows include real, suppressed vetoes.
    u = mask(256)
    team = 0x01010101
    days = tuple(Date(True, (u ^ team) | (1 << (8*(j % 4))), u) for j in range(255))
    last = Date(True, (u ^ team) | (bit << 24), 0x00010001)
    c = Calendar(256, days+(last,), 0x01000100)
    return Interaction("meeting", 256, x=u, tree=banks(8, 4, 8),
                       fields=invite(9, addresses(9, 8, 32), 511), agenda=(c,))


def repair_cases():
    for bit in (0, 1):
        yield Interaction("repair", 8, 7, queue=path(bit))
    for q, values, bit in chain_cases():
        yield Interaction("chain", 3, bit, queue=q, values=values)
    for q, _, _ in list(chain_cases())[:2]:
        yield Interaction("appointment", 3, queue=q, agenda=(Calendar(3, (Date(True, 1, 2),)),))


def shapes(n):
    yield block(n)
    for i in range(1, n):
        for a, b in product(shapes(i), shapes(n-i)):
            yield a.both(b)
            yield a.prefer(b)


def cases(batch):
    if batch == "small":
        for bit in (0, 1):
            yield delay(bit, 0)
            yield delay(bit, 64)
            yield twice(bit)
        yield Interaction("capture", 4, wait=3, phases=(0, 4, 5, 7))
        yield from repair_cases()
    elif batch == "large":
        for bit in (0, 1):
            yield large(bit)
    elif batch == "timing":
        for n in range(1, 5):
            for j, ps in enumerate(product(capture.PHASES, repeat=n)):
                yield Interaction("capture", n, wait=j % 4, phases=ps)
    elif batch == "trees":
        rng = Random(894)
        for n in range(1, 6):
            for q in shapes(n):
                for b in (True, False):
                    fields = ((b, rng.getrandbits(n)), (not b, rng.getrandbits(n)))
                    cs = tuple(Calendar(n, tuple(
                        Date(bool(rng.getrandbits(1)), rng.getrandbits(n), rng.getrandbits(n))
                        for _ in range(rng.randrange(5))), rng.getrandbits(n))
                        for _ in range(1+int(b)))
                    yield Interaction("meeting", n, x=rng.getrandbits(n), tree=q, fields=fields,
                                      agenda=cs)
    elif batch == "queue":
        rng = Random(64)
        for n in range(1, 10):
            for _ in range(25):
                q = Queue(rng.getrandbits(n+1), tuple(rng.getrandbits(j+1) for j in range(n)),
                          tuple(rng.getrandbits(j) for j in range(n)))
                yield Interaction("repair", n, rng.randrange(n), queue=q)
                yield Interaction("appointment", n, queue=q,
                                  agenda=(Calendar(n, (Date(False, mask(n), 0),)),))
    else:
        raise ValueError(batch)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("batch", choices=("small", "large", "queue", "trees", "timing"))
    args = parser.parse_args()
    print(json.dumps(verify(cases(args.batch), raw=True, request=Interaction.request), sort_keys=True))
