"""Exact synthesis in the two-offer slot model, with full renewal and no helpers.

A state is the bit set of pairs still to meet. Every nonempty cut costs one.
Cancel.search proves the partial-request rule, Cancel.budget the complete
counter rule, and Cancel.superset the inclusion pruning. Bounds are on the
abstract search, not the duration a program can run on a particular chip.
"""

from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations

from streaming_wire_cases import require

from .cancellation import extension, group, members, request
from .duplex import duel
from .survivors import order, scores, unpack


@dataclass(frozen=True)
class Result:
    word: tuple
    levels: tuple  # Number of states removed from the queue at each depth.
    visited: int
    attempts: int


@lru_cache(maxsize=8)
def _catalog(n):
    """One cut for each bipartition of a nontrivial subset, up to swapping sides."""
    full = group(n)
    edges = {e: 1 << k for k, e in enumerate(combinations(range(n), 2))}
    triangles = tuple(edges[i, j] | edges[i, k] | edges[j, k]
                      for i, j, k in combinations(range(n), 3))
    incident = tuple(tuple(t for t in triangles if t & bit) for bit in edges.values())
    cuts = []
    for active in range(1, full+1):
        rest = active & (active-1)
        right = rest  # First active member is always on the left.
        while right:
            left = active ^ right
            cut = sum(edges[min(i, j), max(i, j)] for i in members(left) for j in members(right))
            cuts.append((cut, duel(left, right)))
            right = (right-1) & rest
    return edges, triangles, incident, tuple(cuts)


def _constraints(edges, table):
    need = [0]*len(edges)
    for triple, survivor in table.items():
        first = edges[tuple(x for x in triple if x != survivor)]
        for edge in combinations(triple, 2):
            bit = edges[edge]
            if bit != first:
                need[bit.bit_length()-1] |= first
    return need


def _maximal(choices):
    keep = []
    for mask in sorted(choices, key=lambda k: (-k.bit_count(), k)):
        if not any(mask & old == mask for old in keep):
            keep.append(mask)
    return keep


def _search(n, table, digits, *, greedy, cap):
    require(type(n) is int and 1 <= n <= 8, "Exact search supports one to eight members")
    require(type(cap) is int and 0 < cap <= 50_000_000, "Invalid transition budget")
    edges, triangles, incident, cuts = _catalog(n)
    unseen = (1 << len(edges))-1
    if digits is None:
        extension(n, table)  # Validate partial requests and report any cycle.
        need = _constraints(edges, table)
    else:
        order(n, digits)  # Reject unrealizable vectors before using the equality test.

    previous = {unseen: None}
    todo = deque([(unseen, 0)])
    levels = [0]
    attempts = 0
    while todo:
        old, depth = todo.popleft()
        if depth == len(levels):
            levels.append(0)
        levels[depth] += 1
        if not old:
            break
        attempts += len(cuts)
        require(attempts <= cap, "Cut budget exhausted before a solution")
        if digits is None:
            # Partial orders also forbid ties on triangles with no request.
            blocked = sum(1 << i for i in members(old) if need[i] & old)
            open_triples = tuple(t for t in triangles if t & old == t)
        else:
            # A valid vector already rules out two first claims on any triangle.
            blocked = sum(1 << i for i in members(old)
                          if sum(t & old == t for t in incident[i]) != digits[i])
            open_triples = ()
        choices = {}
        for cut, op in cuts:
            hit = cut & old
            if not hit or hit & blocked or hit in choices:
                continue
            if any((t & hit).bit_count() > 1 for t in open_triples):
                continue
            choices[hit] = op
        for hit in _maximal(choices):
            new = old ^ hit
            if new not in previous:
                require(len(previous) < 100_000, "State budget exhausted before a solution")
                previous[new] = old, choices[hit]
                todo.append((new, depth+1))
            if greedy:
                break
    require(0 in previous, "Incomplete search despite a feasible policy")
    path = []
    state = 0
    while previous[state] is not None:
        state, op = previous[state]
        path.append(op)
    word = tuple(reversed(path))
    if digits is None:
        actual = request(n, word)
        require(all(actual[k] == v for k, v in table.items()), "Incorrect survivor")
    else:
        require(scores(n, word) == digits, "Incorrect counters")
    return Result(word, tuple(levels), len(previous), attempts)


def shortest(n, requests, *, cap=20_000_000):
    """Minimize slot count over all completions of a partial prescription."""
    return _search(n, requests, None, greedy=False, cap=cap)


def by_code(n, value, *, cap=20_000_000, greedy=False):
    """Exact on a complete rule unless the largest-next-cut control is requested."""
    require(type(n) is int and 1 <= n <= 8, "Exact search supports one to eight members")
    return _search(n, None, unpack(n, value), greedy=greedy, cap=cap)
