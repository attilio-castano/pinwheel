"""How short can a repeated marker word be with two fixed local settings?

Every search exhausts a finite graph. No compiler or protocol oracle.
See docs/research/collective-core.md for the model and quantifiers.
"""

from collections import deque
from functools import lru_cache
from itertools import combinations, product
import json

from streaming_wire_cases import require

# A local setting chooses silence, A or B and any of the four listener masks.
SETTINGS = tuple(product(range(3), range(4)))
MARKERS = range(4)
PHASES = (0, 4, 5, 6)  # late 6 and 7 have identical successors modulo this quotient
NO = 255


@lru_cache(maxsize=320)
def contact(due, vote, keep, listen):
    """Scan physical times, independently of duplex.Action.next_phase."""
    for t in range(4, 8):
        side = 1 if t < 6 else 2
        low = vote & side or (t % 2 and keep & side)
        tapped = (t % 2 == 0 and listen & side) or t <= due + 1
        if due <= t and low and tapped:
            return min(t, 6)
    return 0


def advance(row, choices, keep):
    vote = 0
    for old, (offer, _) in zip(row, choices, strict=True):
        if not old:
            vote |= offer
    return tuple(contact(old, vote, keep, d)
                 for old, (_, d) in zip(row, choices, strict=True))


class Graph:
    def __init__(self, n, roles, zero):
        require(n in (2, 4) and zero in (4, 5), "Unsupported register")
        self.n = n
        rows = tuple(product(PHASES, repeat=n))
        ref = {x: i for i, x in enumerate(rows)}
        self.edges = [
            {bytes(ref[advance(x, v, c)] for x in rows).ljust(256, b"\0")
             for v in product(roles, repeat=n)}
            for c in MARKERS]
        # NO is a sentinel only in the projected result. State 255 is valid.
        self.read = bytes(NO if 6 in row else sum((a == 0) << i for i, a in enumerate(row))
                          for row in rows).ljust(256, b"\0")
        self.start = bytes(ref[tuple(0 if x >> i & 1 else zero for i in range(n))]
                           for x in range(1 << n))

    def exhaust(self, *, free=None, period=None):
        """At two sites keep the entire function. At four follow the all-one input.

        Sorting the other images is exact for this question. All sites keep
        their labels. Only the identities of the other input rows are erased.
        """
        require((free is None) != (period is None), "Choose one marker source")
        ops = ([set().union(*(self.edges[k] for k in free))] if free is not None
               else [self.edges[k] for k in period])
        ordered = self.n == 2
        start = (0, self.start, 0) if ordered else (0, bytes(sorted(self.start)), self.start[-1])
        queue, seen = deque([start]), {start}
        outputs = set()
        steps = 0
        while queue:
            t, images, tracked = queue.popleft()
            register = images.translate(self.read)
            if NO not in register and len(set(register)) == len(images):
                outputs.add(register if ordered else self.read[tracked])
            phase = (t+1) % len(ops)
            for op in ops[t]:
                after = images.translate(op)
                if len(set(after)) < len(images):
                    # A suffix can never undo an exact collision.
                    continue
                state = ((phase, after, 0) if ordered else
                         (phase, bytes(sorted(after)), op[tracked]))
                if state not in seen:
                    queue.append(state)
                    seen.add(state)
            steps += len(ops[t])
            require(steps <= 49_000_000 and len(seen) <= 1_750_000, "Search budget")
        return outputs, len(seen), steps


def rhythms():
    for k in range(1, 5):
        for w in product(MARKERS, repeat=k):
            if all(w != w[:p]*(k//p) for p in range(1, k)):
                yield w


def replay():
    """One dictionary, and in the periodic question one rhythm, for every width."""
    tally = dict(searches=0, states=0, transitions=0)

    def count(graph, **choice):
        images, states, steps = graph.exhaust(**choice)
        tally["states"] += states
        tally["transitions"] += steps
        tally["searches"] += 1
        require(tally["transitions"] <= 49_000_000 and tally["states"] <= 1_750_000,
                "Total replay budget")
        return images

    pairs = []
    possible = []
    clocks = []
    ends = set()
    for roles in combinations(SETTINGS, 2):
        graph = Graph(2, roles, 4)
        for pair in combinations(MARKERS, 2):
            if len(count(graph, free=pair)) == 24:
                pairs.append((roles, pair))
        if len(count(graph, free=MARKERS)) == 24:
            possible.append(roles)
    for roles in possible:
        small = Graph(2, roles, 4)
        periods = [w for w in rhythms() if len(count(small, period=w)) == 24]
        if periods:
            big = Graph(4, roles, 5)
            for w in periods:
                result = count(big, period=w)
                require(0 not in result, "Short clock moved full to empty")
                ends.update(result)
            clocks.append((roles, ["".join("-AB+"[k] for k in w) for w in periods]))
    return dict(**tally, pairs=pairs, free=possible, rhythms=len(list(rhythms())),
                candidates=clocks, full=sorted(ends))


if __name__ == "__main__":
    print(json.dumps(replay(), sort_keys=True))
