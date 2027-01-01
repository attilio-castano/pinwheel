"""Shortest small programs by quotienting copies of each role.

This is a search over words shared by sites in the same role. It never
tests a single placement as a proxy for all inputs. See FlowPopulation
and the two-group calculation in collective-core.md. No emitter imports.
"""

import json
from collections import deque
from functools import lru_cache
from itertools import product

from streaming_wire_cases import require

A, FREE, B = range(3)


def trio():
    for p in range(4):
        yield B, True, p, 3 ^ p, False
    for side, p in product((A, B), range(4)):
        yield side, False, 3, p, False


def core(quiet=False):
    for a, k, s, t in product((A, B), (True, False), range(4), range(4)):
        yield a, k, s, t, False
        if quiet and a == A:
            yield a, k, s, t, True


def halves():
    """Two copies per role. For a mixed role the lower copy starts absent."""
    return ((0, 0), (1, 1), (0, 1))


def ternary(x):
    return sum(v * 3**i for i, v in enumerate(x))


def step(x, roles, op):
    """Every site has just one of three states. The answer is an OR."""
    side, keep, p, d, quiet = op
    v = any(h == FREE and p >> r & 1 for h, r in zip(x, roles, strict=True))

    def to(h, r):
        if h == FREE and v and d >> r & 1:
            return side
        if (h == side and not keep and not v) or (quiet and h == B):
            return FREE
        return h

    return ternary(to(h, r) for h, r in zip(x, roles, strict=True))


@lru_cache(maxsize=6)
def states(size):
    return tuple(row[::-1] for row in product(range(3), repeat=size))


def lookup(roles, op):
    return bytes(step(x, roles, op) for x in states(len(roles))).ljust(256, b"\0")


def show(op):
    side, keep, p, d, quiet = op
    return ("A" if side == A else "B") + ("+" if keep else "-") + str(p) + str(d) + "!"*quiet


def search(initial, roles, alphabet, targets, *, merge=False):
    """BFS on the ordered tuple of all input images.

    A collision cannot be undone. In a search to merge rows 0 and 1
    they alone may coalesce. Even a single mixed role may not collapse
    inside one row since it has to end mixed. With identical local
    instructions the two copies then stay equal for the entire suffix.
    """
    edges = {}
    for op in alphabet:
        edges.setdefault(lookup(roles, op), op)
    start = bytes(map(ternary, initial))
    todo = {bytes(start[i] for i in order): name for name, order in targets.items()}
    require(len(todo) == len(targets) and all(
        (end[0] == end[1]) == merge and len(set(end)) == len(end)-merge
        for end in todo), "Unexpected goal or collision")
    tests = []
    for i in range(1, len(roles)):
        if roles[i] != roles[i-1]:
            continue
        where = tuple(k for k, x in enumerate(initial) if x[i] != x[i-1])
        good = bytes(x[i] != x[i-1] for x in states(len(roles))).ljust(256, b"\0")
        require(all(bytes(end[k] for k in where).translate(good).count(0) == 0 for end in todo),
                "Mixed groups must survive")
        tests.append((where, good))
    queue = deque([start])
    # Indices of edges suffice for a witness. Unused duplicates cost no search.
    paths = {start: ()}
    ops = tuple(edges.values())
    results, count = {}, 0
    while queue:
        old = queue.popleft()
        if old in todo:
            results[todo.pop(old)] = [show(ops[j]) for j in paths[old]]
            if not todo:
                break
        for j, edge in enumerate(edges):
            after = old.translate(edge)
            if after in paths:
                continue
            if len(set(after)) != len(after) - (merge and after[0] == after[1]):
                continue
            if any(any(not good[after[k]] for k in where) for where, good in tests):
                continue
            paths[after] = paths[old] + (j,)
            queue.append(after)
        count += len(edges)
        require(count < 49_000_000 and len(paths) < 1_750_000, "Partition budget exceeded")
    return dict(edges=len(edges), states=len(paths), trials=count, found=results,
                unreachable=sorted(todo.values()))


def exchange(size, i, j):
    return tuple(j if a == i else i if a == j else a for a in range(size))


def both(alphabet, merge=False):
    initial = [low + high for high, low in product(halves(), repeat=2)]
    targets = ({"put": (1,) + tuple(range(1, 9))} if merge else
               {"proper": exchange(9, 0, 1), "full": exchange(9, 0, 4)})
    return search(initial, (0, 0, 1, 1), alphabet, targets, merge=merge)


def minimum(alphabet):
    # Three distinct sites, no symmetry constraint. Controls at site 1,
    # flipped target at site 0, unrelated bit at site 2.
    initial = [row[::-1] for row in product(range(2), repeat=3)]
    return search(initial, (0, 1, 2), alphabet,
                  {"gate": tuple(x if x & 2 else x ^ 1 for x in range(8))})


def replay():
    yield "one-role", search(halves(), (0, 0), core(), {"flip": exchange(3, 0, 1)})
    yield "no-protect", both(op for op in trio() if not op[1])
    yield "trio", both(trio())
    yield "trio-merge", both(trio(), merge=True)
    yield "core", both(core())
    yield "release", both(core(True))
    for quiet in (False, True):
        alphabet = ((a, k, s, t, q) for a, k, s, t in product(
            (A, B), (True, False), range(8), range(8))
            for q in ((False, True) if quiet and a == A else (False,)))
        yield "gate-release" if quiet else "gate-core", minimum(alphabet)


if __name__ == "__main__":
    for name, answer in replay():
        print(json.dumps(dict(partition=name, **answer)), flush=True)
