"""Exact synthesis of programs with a fixed public prefix and suffix.

Run with PYTHONPATH=scripts python3.12 -B -m collective.flow_synthesis.
The state of a search is the set of local transformations possible with
one shared word and *all* choices of listening masks. Each site gets its
own choice. No call to the slot, clock or packet interpreter.
"""

from collections import Counter, deque
from functools import cache
from itertools import combinations, product

from streaming_wire_cases import require

# Indices are the four continuation classes. See FlowMemory.lean.
TIMES = (0, 4, 5, 6)
IDENTITY = (0, 1, 2, 3)
INPUT = (1, 2, 0)  # incoming zero at 4 and 5, then incoming one
EITHER = ((1, 2),)
TOGETHER = ((0, 3),)
ON_OFF = ((0, 1), (0, 2), (2, 3), (1, 3))


def first(p, vote, keep, listen):
    """Find the earliest enabled intersection in a twelve-clock cell."""
    for t in range(4, 8):
        side = 1 if t < 6 else 2
        bus = vote & side or t % 2 and keep & side
        low = t <= p+1 or t % 2 == 0 and listen & side
        if t >= p and bus and low:
            return TIMES.index(min(6, t))
    return 0


@cache
def action(vote, keep, listen):
    return tuple(first(t, vote, keep, listen) for t in TIMES)


def after(x, u):
    return tuple(u[i] for i in x)


def contacts(voices):
    # A positive vote covers its own marker. Keep just one representative.
    return [(v, k) for v, k in product(range(4), repeat=2) if v.bit_count() <= voices and not v & k]


def spaces(voices=2):
    """BFS by public word length. A state determines all future possibilities."""
    initial = frozenset([IDENTITY])
    seen = {initial: ()}
    todo = deque([initial])
    alphabet = {a: tuple(action(*a, d) for d in range(4)) for a in contacts(voices)}
    while todo:
        state = todo.popleft()
        for symbol, letters in alphabet.items():
            new = frozenset(after(x, u) for x in state for u in letters)
            if new not in seen:
                seen[new] = seen[state]+(symbol,)
                todo.append(new)
    return seen


def project(seen, f):
    """Keep a shortest representative for identical projected sets."""
    reduced = {}
    for state, word in seen.items():
        reduced.setdefault(frozenset(map(f, state)), word)
    return reduced


def bit(y):
    return (1, 0, 0, 2)[y]  # 2 marks a late hold, which is invalid at output


def output(t):
    if 2 in t or t[0] != t[1]:
        return None
    return t[0]+2*t[2]


def fixed(seen):
    """Minimum lengths for sets of unary operations, mask bit i requests function i."""
    best = {}
    for state, word in seen.items():
        modes = {output(tuple(bit(x[i]) for i in INPUT)) for x in state}
        mask = all_modes = sum(1 << i for i in modes if i is not None)
        while mask:
            best.setdefault(mask, word)
            mask = (mask-1) & all_modes
    return best


def choices(a, b, k, start, end):
    """All binary results for this prefix/suffix pair. Both branches use the same d."""
    found = 0
    for d in range(4):
        u = output(after(after(start, action(a, k, d)), end))
        v = output(after(after(start, action(b, k, d)), end))
        if u is not None and v is not None:
            found |= 1 << (u+4*v)
    return found


def switched(seen, branches):
    """Exhaust all lengths with one slot changing from a to b, markers fixed.

    A private program consists of a path to an input triple, one listen
    choice and one path out. All three choices are independent. Project
    the suffix to output labels only after closing the full state space.
    """
    pre = project(seen, lambda x: after(INPUT, x))
    post = project(seen, lambda x: tuple(map(bit, x)))
    starts = set().union(*pre)
    ends = set().union(*post)
    best = {}
    for (a, b), k in product(branches, range(4)):
        pair = {(x, y): choices(a, b, k, x, y) for x in starts for y in ends}
        for suffix, right in post.items():
            support = {}
            for x in starts:
                mask = 0
                for y in suffix:
                    mask |= pair[x, y]
                support[x] = mask
            for prefix, left in pre.items():
                mask = 0
                for x in prefix:
                    mask |= support[x]
                w = left+(((a, b), k),)+right
                if mask not in best or len(w) < len(best[mask]):
                    best[mask] = w
    return best


def shortest(best, target):
    return min((w for mask, w in best.items() if mask & target == target), key=len, default=None)


def check_cuts():
    # A single side has three waveforms. Vary it arbitrarily, including its marker.
    # Test all incoming pairs and all final observations of being ready.
    all_maps = set().union(*spaces())
    pairs = crossed = 0
    for (a, k), (b, l) in combinations(contacts(2), 2):
        if ((a ^ b) | (k ^ l)) == 3:
            continue
        pairs += 1
        for d, (i, j) in product(range(4), combinations(IDENTITY, 2)):
            x = after((i, j), action(a, k, d))+after((i, j), action(b, l, d))
            for y in all_maps:
                u, v, r, s = (z == 0 for z in after(x, y))
                crossed += int(u == s != v == r)
    require(not crossed, "One side reversed the two states")
    return pairs


def scan():
    for voices in (1, 2):
        seen = spaces(voices)
        maps = set().union(*seen)
        ranks = dict(sorted(Counter(len(set(x)) for x in maps).items()))
        unary = fixed(seen)
        print("voices", voices, "spaces", len(seen), "maps by rank", ranks)
        print("unary", [len(unary[i]) if i in unary else None for i in range(1, 16)])
        require(len(unary[2]) == 3 and (6 in unary) == (voices == 2), "Unexpected unary selector")
        if voices == 2:
            require(len(unary[15]) == 8 and ranks == {1: 4, 2: 72, 3: 7, 4: 1}, "Closure changed")
    print("single-side comparisons", check_cuts())
    for name, shape, size, maximum in (
            ("on/off", ON_OFF, 18, 0xfdbf), ("early/late", EITHER, 15, 0xffff),
            ("neither/both", TOGETHER, 14, 0xffff)):
        best = switched(seen, shape)
        union = 0
        for mask in best:
            union |= mask
        word = shortest(best, maximum)
        require(union == maximum and word and len(word) == size, "Binary envelope changed")
        print(name, len(best), hex(union), len(word), word)
        for need in (0x40, 0x440, 0x4444):
            w = shortest(best, need)
            print("  target", hex(need), len(w) if w else None, w)


if __name__ == "__main__":
    scan()
