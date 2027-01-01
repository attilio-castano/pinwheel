"""Synthesize a survivor policy from triple queries. No truth table on 2^n subsets.

The proof for arbitrary masks with full renewal is Cancel.interface.
All leaf identities are integers 0 .. n-1. A request maps an increasing
triple to the name which must be left live, not to the first pair.
"""

from dataclasses import dataclass
from graphlib import CycleError, TopologicalSorter
from itertools import combinations

from streaming_wire_cases import require

from .duplex import Action, duel, initialize, parity


def group(n):
    require(type(n) is int and n > 0, "Positive arity required")
    return (1 << n)-1


def members(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length()-1


def remaining(word, live):
    for op in word:
        require(op.keep == 3, "Cancellation needs full renewal")
        a, b = op.votes(live)
        live &= ~((op.d if a else 0) | (op.e if b else 0))
    return live


def priorities(n, word):
    """First contact for each pair. First arrows must be reciprocal."""
    full = group(n)
    unresolved = [full ^ (1 << i) for i in range(n)]
    order = {}
    for t, op in enumerate(word):
        require(isinstance(op, Action) and op.ports <= full and op.keep == 3, "Outside domain")
        for i in members(op.a | op.b):
            bit = 1 << i
            drop = op.d if bit & op.a else op.e
            require(not drop & bit, f"Loop at {t} on {i}")
            for j in members(unresolved[i] & drop):
                back = op.d if op.a >> j & 1 else op.e if op.b >> j & 1 else 0
                require(back & bit, f"One-way first contact at {t} on {i},{j}")
                unresolved[i] ^= 1 << j
                unresolved[j] ^= bit
                order[min(i, j), max(i, j)] = t
    require(not any(unresolved), "Unmet pair")
    return order


def request(n, word):
    ranks = priorities(n, word)
    table = {}
    for a, b, c in combinations(range(n), 3):
        times = ranks[b, c], ranks[a, c], ranks[a, b]
        first = min(times)
        require(times.count(first) == 1, f"Tied minimum on {a},{b},{c}")
        table[a, b, c] = (a, b, c)[times.index(first)]
    return table


def extension(n, table):
    """Check even a partial prescription, naming an actual cycle if it fails."""
    group(n)
    pred = {edge: set() for edge in combinations(range(n), 2)}
    for triple, survivor in table.items():
        require(len(triple) == 3 and tuple(sorted(set(triple))) == triple and
                all(type(x) is int and 0 <= x < n for x in triple) and
                type(survivor) is int and survivor in triple, "Bad triple")
        first = tuple(x for x in triple if x != survivor)
        for edge in combinations(triple, 2):
            if edge != first:
                pred[edge].add(first)
    # Stable order for receipts, including predecessor traversal.
    graph = TopologicalSorter({edge: sorted(s) for edge, s in pred.items()})
    try:
        return tuple(graph.static_order())
    except CycleError as error:
        raise RuntimeError(f"First conflict cycle {error.args[1]}") from error


def singleton(i, j):
    return duel(1 << i, 1 << j)


def bound(n):
    group(n)
    return n*(n-1)//2-n+2 if n > 1 else 0


def compress(n, order):
    """Defer a reverse spanning tree of pairs to one simultaneous cut."""
    full = group(n)
    require(len(order) == n*(n-1)//2 and
            {tuple(sorted(k)) for k in order} == set(combinations(range(n), 2)), "Bad order")
    if n < 2:
        return ()
    roots = list(range(n))
    colors = [0]*n
    early = []
    for i, j in reversed(order):
        a, b = roots[i], roots[j]
        if a == b:
            early.append(singleton(i, j))
            continue
        flip = colors[i] == colors[j]
        for k, label in enumerate(roots):
            if label == b:
                roots[k] = a
                colors[k] ^= flip
    one = sum(c << i for i, c in enumerate(colors))
    word = tuple(reversed(early))+(duel(one, full ^ one),)
    require(len(word) == bound(n) and len(set(roots)) == 1, "Spanning tree size")
    return word


def synthesize(n, table):
    order = extension(n, table)
    word = compress(n, order)
    observed = request(n, word)
    require(all(observed[k] == v for k, v in table.items()), "Wrong policy")
    return word


def hard_order(n):
    """A triangle chain. Consecutive pairs share an endpoint until the final tree."""
    group(n)
    if n < 2:
        return ()
    order = [(n-2, n-1)]
    for i in reversed(range(n-2)):
        first, second = order[0]
        # Reserve (i, first) as the closing side of the turn into the next star.
        star = [(i, j) for j in range(i+1, n) if j not in (first, second)]
        order = star+[(i, second)]+order+[(i, first)]
    return tuple(order)


def challenge(n):
    order = hard_order(n)
    word = compress(n, order)
    answers = request(n, word)
    required = {}
    for ab, bc in zip(order[:bound(n)-1], order[1:bound(n)]):
        triple = tuple(sorted(set(ab+bc)))
        require(len(triple) == 3 and answers[triple] not in ab, "Broken chain")
        required[triple] = answers[triple]
    return word, required


def snake(rows, cols):
    """Program a p by q chain in pq slots, including all same-side cancellations."""
    p, q = group(rows), group(cols) << rows
    word = []
    for i in range(rows):
        seen = 0
        for j in list(members(q))[::(-1 if i % 2 else 1)]:
            a, b = 1 << i, 1 << j
            left = a | (seen if i == rows-1 else 0)
            right = b | (p & (a-1) if not seen else 0)
            word.append(duel(left, right))
            seen |= b
    return tuple(word)


def tree(n, *, balanced=True):
    """A postorder compiler. Pick near-even blocks or an ordered left fold."""
    group(n)

    def visit(lo, hi):
        if lo+1 == hi:
            return 1 << lo
        mid = (lo+hi)//2 if balanced else hi-1
        a, b = visit(lo, mid), visit(mid, hi)
        out.append(duel(a, b))
        return a | b

    out = []
    visit(0, n)
    return tuple(out)


@dataclass(frozen=True)
class Problem:
    n: int
    program: tuple
    inputs: int

    def packet(self):
        """Prime all eligibility, perform cancellations, then observe the survivor.

        A credit is saved once per pair and for no other slots. The RX returns
        the second least significant bit of the Hamming weight.
        """
        full = group(self.n)
        request(self.n, self.program)
        require(all(op == duel(op.a, op.b) for op in self.program), "Need cancellation masks")
        slots = (initialize(self.n, self.inputs),)+self.program+(duel(full, 0),)
        tape = parity(self.n, slots)
        log = tuple(tape.run())
        witness = remaining(self.program, self.inputs)
        require(witness == log[-2].left and witness.bit_count() == self.inputs.bit_count() % 2 and
                tape.total(log) == self.inputs.bit_count()//2, "Wrong count or witness")
        return tape
