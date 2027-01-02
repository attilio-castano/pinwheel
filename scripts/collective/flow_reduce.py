"""Exact two-into-one reduction for the positive OR register.

The observation is all output bits with the helpers ready. Do not use
this when an intermediate probe, the public word or the dates matter.
Work is polynomial in the register width, with no traversal of its states.
"""

from dataclasses import dataclass, replace

from streaming_wire_cases import require

from .flow_logic import Update
from .flow_register import mask


@dataclass(frozen=True)
class Conflict:
    """Two inputs agree at site i and on the proposed vote but differ at output i."""
    sources: int
    i: int
    x: int
    y: int


def candidates(u, v):
    """At most two voter sets suffice, including for pointwise operations.

    If a slice with x[i] fixed varies, changing a single other bit from zero
    finds a voter. In a one-OR realization this detects exactly all voters
    except possibly i. No such variation in a realizable map means that
    every output is unary. All sites voting then maximizes the number of
    unreachable cold entries at which we can request the identity.
    """
    def value(x):
        return v.apply(u.apply(x))

    base = value(0)
    singles = [value(1 << i) for i in range(u.n)]
    for i, y in enumerate(singles):
        pin = 1 << i
        changes = sum(1 << j for j, z in enumerate(singles) if j != i and (base ^ z) & pin)
        if changes:
            return changes, changes | pin
        changes = sum(1 << j for j in range(u.n)
                      if j != i and (y ^ value(pin | 1 << j)) & pin)
        if changes:
            # If i voted, x[i] = 1 would have already decided the question.
            return (changes,)
    return 0, mask(u.n)


def bit(f, x, c):
    return f >> (x+2*c) & 1


def _join(left, right):
    """OR possible votes of disjoint sets of sites. Keep a witnessing input."""
    result = {}
    for c, x in left.items():
        for d, y in right.items():
            result.setdefault(c | d, x | y)
    return result


def _local(u, v, sources, c, i, x):
    pin = 1 << i
    y = bit(u.tables[i], x, c)
    # The first vote, second vote and proposed replacement.
    return ((x if u.sources & pin else 0) |
            (2*y if v.sources & pin else 0) |
            (4*x if sources & pin else 0))


def try_mask(u, v, sources):
    """Synthesize a replacement or exhibit a conflicting pair for this mask."""
    require(isinstance(u, Update) and isinstance(v, Update) and u.n == v.n and
            type(sources) is int and 0 <= sources < 1 << u.n, "Incompatible reduction")
    seen = [{} for _ in range(u.n)]
    for c in (0, 1):
        # Guess the first OR. A way to realize the guess must reproduce it.
        ways = [{_local(u, v, sources, c, j, x): x << j for x in (0, 1)}
                for j in range(u.n)]
        suffix = [None]*u.n + [{0: 0}]
        for j in reversed(range(u.n)):
            suffix[j] = _join(ways[j], suffix[j+1])
        prefix = {0: 0}
        for i in range(u.n):
            other = _join(prefix, suffix[i+1])
            for x in (0, 1):
                local = _local(u, v, sources, c, i, x)
                y = bit(u.tables[i], x, c)
                for rest, w in other.items():
                    votes = rest | local
                    if votes & 1 != c:
                        continue
                    slot = x+2*(votes >> 2)
                    z = bit(v.tables[i], y, votes >> 1 & 1)
                    witness = w | (x << i)
                    first, ref = seen[i].setdefault(slot, (z, witness))
                    if z != first:
                        return Conflict(sources, i, ref, witness)
            prefix = _join(prefix, ways[i])
    # Default to KEEP on unreachable entries. This permits the shorter template.
    tables = tuple(sum(col.get(k, (k & 1,))[0] << k for k in range(4)) for col in seen)
    return Update(sources, tables)


def reductions(u, v):
    """Return a certificate for each sufficient candidate mask."""
    require(isinstance(u, Update) and isinstance(v, Update) and u.n == v.n, "Incompatible widths")
    return tuple(try_mask(u, v, s) for s in candidates(u, v))


def fuse(u, v):
    valid = (r for r in reductions(u, v) if isinstance(r, Update))
    return min(valid, key=lambda r: (not r.short, r.sources.bit_count(), r.sources), default=None)


def simplify(rules):
    """Greedily remove identities and reduce neighbors. No global minimum claim."""
    out = []
    n = None
    for u in rules:
        require(isinstance(u, Update), "Expected logic updates")
        require(n is None or n == u.n, "Incompatible widths")
        n = u.n
        u = replace(u, allow_short=True)
        while True:
            if all(f == 10 for f in u.tables):
                break
            shorter = fuse(out[-1], u) if out else None
            if shorter is None:
                out.append(u)
                break
            u = shorter
            out.pop()
    return tuple(out)
