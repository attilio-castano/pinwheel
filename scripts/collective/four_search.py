"""Search a finite library of four-command phases. See collective-core.md.

The three low bits are target, control, spare. Every other site has
the same mask bits. It must finish with its original membership, for
all four combinations of present and missing outside sites. The
algorithm never needs to enumerate the data width.
"""

from collections import deque
from heapq import heappop, heappush
from itertools import product

from streaming_wire_cases import require

from .flow_four import Question, Protect, RETIRE, WAKE

FULL = 8  # symbol for the entire group including bystanders


def tests():
    """BFS from all free. One bit of truth per local membership.

    Evaluate with at least one bystander present. Only U addresses
    bystanders. If no site is present, L is empty regardless of flag.
    """
    hits = [sum(1 << x for x in range(8) if x & a) for a in range(8)] + [255]
    words = {255: ()}
    todo = deque(words)
    while todo:
        old = todo.popleft()
        for a, hit in enumerate(hits):
            new = 255 ^ (old & hit)
            if new not in words:
                words[new] = words[old]+(a,)
                todo.append(new)
    return words


def outcome(x, free, priority, add):
    if not free:
        # When there is something to add, require a local missing
        # speaker other than the targets, even with no bystanders.
        if add & ~x and not (7 & ~x & ~add):
            return -1
        return x | add
    # A present bystander would be lost without an early positive.
    winners = x
    picked = False
    for a in priority:
        if winners & a:
            winners &= a
            picked = True
    if not picked:
        return -1
    if winners & ~add:
        winners &= ~add
    return x ^ winners


def expand(phase, sites=5):
    tests, priority, add = phase
    group = (1 << sites)-1
    word = [Question(a if a < FULL else group) for a in tests]
    word.extend(Protect(a) for a in priority)
    if add:
        word.extend([WAKE, Protect(group ^ add)])
    word.extend([RETIRE, Question(0)])
    return tuple(word)


def library():
    """One cheapest description for each partial map, no elided clears."""
    out = {}
    for flags, qs in tests().items():
        for length in range(3):
            for priority in product(range(1, 8), repeat=length):
                for add in range(8):
                    word = (qs, priority, add)
                    price = len(qs)+length+2*bool(add)+2
                    m = tuple(outcome(x, flags & (1 << x), priority, add)
                              for x in range(8))
                    if len(set(m)-{-1}) >= 4 and (m not in out or price < out[m][0]):
                        out[m] = (price, word)
    return out


def search():
    lib = library()
    start = tuple(range(4))
    goal = (1, 0, 2, 3)
    cache = {}
    costs, history = {start: 0}, {start: ()}
    todo = [(0, start)]
    attempts = 0
    while todo:
        cost, state = heappop(todo)
        if cost != costs[state]:
            continue
        if state == goal:
            result = history[state]
            require(sum(len(expand(step)) for step in result) == cost, "Wrong path cost")
            return dict(predicates=len(tests()), maps=len(lib), prefixes=len(costs),
                        transitions=attempts, path=result, slots=cost)
        group = tuple(sorted(state))
        if group not in cache:
            # Restrict to this four-row code, then relabel inputs on reuse.
            best = {}
            for m, (price, word) in lib.items():
                after = tuple(m[x] for x in group)
                if -1 not in after and len(set(after)) == 4:
                    if after not in best or price < best[after][0]:
                        best[after] = price, word
            cache[group] = best
            attempts += len(lib)
        order = [group.index(x) for x in state]
        for after, (price, word) in cache[group].items():
            new = tuple(after[i] for i in order)
            if new not in costs or cost+price < costs[new]:
                costs[new] = cost+price
                history[new] = history[state]+(word,)
                heappush(todo, (cost+price, new))
        attempts += len(cache[group])
        require(attempts < 45_000_000, "Partition budget exceeded")
    raise AssertionError("No controlled flip in this library")

def orders(n):
    """Enumerate all priority lists by their action, distinguishing all ties."""
    masks = range(1 << n)
    seen = {tuple(masks)}
    todo = deque(seen)
    while todo:
        old = todo.popleft()
        for p in masks:
            new = tuple((x & p) or x for x in old)
            if new not in seen:
                seen.add(new)
                todo.append(new)
    return sorted(seen)


def orders_check(n):
    """Every permutation admitted by two arbitrary lists (including extra ones).

    Choose distinct outputs for every nonempty input. The remaining output
    for empty must be possible from some source. Each list is specified by
    how it reduces every set of free people, independently of the other.
    """
    require(n in (1, 2, 3, 4), "Small orders only")
    u = (1 << n)-1
    priority = orders(n)
    value = [None]*(u+1)
    accepted = set()
    transitions = 0
    worst = 0

    def visit(todo, used, depth):
        nonlocal transitions, worst
        if depth == u:
            value[0] = ((1 << (u+1))-1 ^ used).bit_length()-1
            key = tuple(value)
            if key not in accepted:
                accepted.add(key)
                for i in range(n):
                    count = sum((x ^ y) >> i & 1 for x, y in enumerate(value))
                    worst = max(worst, min(count, u+1-count))
            return
        x, choices = todo[depth]
        for y in choices:
            transitions += 1
            if not used >> y & 1:
                value[x] = y
                visit(todo, used | (1 << y), depth+1)

    for first, second in product(priority, repeat=2):
        todo = [(x, sorted({x ^ first[x], u ^ second[u ^ x]})) for x in range(1, u+1)]
        if len({y for _, choices in todo for y in choices} | {u ^ second[u]}) < u+1:
            continue
        visit(sorted(todo, key=lambda t: len(t[1])), 0, 0)
        require(transitions < 40_000_000 and len(accepted) < 1_700_000,
                "Order partition budget exceeded")
    require(worst <= 4*n, "Sign bound violated")
    return dict(bits=n, orders=len(priority), maps=len(accepted), transitions=transitions,
                worst=worst)


def reversible(*, modes="four"):
    """Two sites, every injective prefix. Encode sites in base three.

    Use 0 for A, 1 for free and 2 for B. No schedule, holds or interpreter
    code is shared with the compiler. Record shortest permutation lengths.
    """
    u = 3
    if modes == "four":
        ops = [(0, False, u, 0), (0, True, u, u)]
        for p in range(4):
            ops.extend(((2, False, p, u), (2, True, p, p ^ u)))
    else:
        require(modes in ("expire", "core"), "Unknown vocabulary")
        ops = list(product((0, 2), (False,) if modes == "expire" else (False, True),
                           range(4), range(4)))

    def step(code, side, keep, voters, listeners):
        sites = code % 3, code // 3
        answered = any(s == 1 and voters >> i & 1 for i, s in enumerate(sites))
        out = 0
        for i, state in enumerate(sites):
            if state == 1 and answered and listeners >> i & 1:
                state = side
            elif state == side and not keep and not answered:
                state = 1
            out += state * 3**i
        return out

    start = (0, 1, 3, 4)
    edges = [tuple(step(i, *op) for i in range(9)) for op in ops]
    cost = {start: 0}
    queue = deque(cost)
    lengths = {}
    while queue:
        state = queue.popleft()
        if set(state) == set(start):
            lengths[tuple(map(start.index, state))] = cost[state]
        for edge in edges:
            nxt = tuple(map(edge.__getitem__, state))
            if len(set(nxt)) == 4 and nxt not in cost:
                cost[nxt] = cost[state]+1
                queue.append(nxt)
    return dict(modes=modes, prefixes=len(cost), maps=len(lengths), worst=max(lengths.values()),
                controlled=lengths.get((1, 0, 2, 3)))


if __name__ == "__main__":
    import json

    for modes in ("four", "expire", "core"):
        print(json.dumps(reversible(modes=modes)), flush=True)
    for bits in range(1, 5):
        print(json.dumps(orders_check(bits)), flush=True)
    print(json.dumps(search()), flush=True)
