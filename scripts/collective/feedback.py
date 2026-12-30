"""Synthesize five-state machines from a pair of cross-connected guards.

One symbol is three copies of a data level and a low boundary.
The state is indexed by raw tests. A release observed at raw time t
depends on the phase at t-2. Keep both wires for both delay stages.
"""
from collections import deque
from functools import cache
from itertools import product
from typing import NamedTuple

from streaming_wire_cases import require

IDENTITY = tuple(range(5))
ROTATE = (1, 2, 3, 4, 0)
OPERATIONS = tuple(product(IDENTITY, repeat=5))
PREFIX = "11010"
QUIET = "00000000000000011000000011111111"
PASS = "1"*32
SIGNATURES = ("0100", "1001", "0010", "0101", "1010")


class State(NamedTuple):
    c: int
    e: int
    u: int
    v: int
    next_u: int
    next_v: int


# At the end of the first TX symbol and at operation boundaries.
FIRST = State(2, 0, 1, 1, 1, 1)
PHASES = (State(1, 10, 1, 0, 1, 0), State(5, 6, 0, 0, 0, 0),
          State(1, 2, 1, 0, 1, 0), State(0, 0, 0, 0, 0, 0), State(5, 0, 0, 0, 0, 0))


def tick(s, x):
    c = 5 if s.c == 0 and not x and not s.v else max(0, s.c-1)
    e = 10 if s.e == 0 and not x and s.u else max(0, s.e-1)
    return State(c, e, s.next_u, s.next_v, int(1 <= s.c <= 4), int(1 <= s.e <= 2))


def symbol(s, b):
    for x in (b, b, b, 0):
        s = tick(s, x)
    return s


def run(s, word):
    taps = []
    for b in word:
        taps.append(str(s.u))
        s = symbol(s, int(b))
    return s, "".join(taps)


def graph():
    """Intern reachable states. The first 5 indices are the represented states."""
    states = list(PHASES)
    ids = dict(zip(states, IDENTITY, strict=True))
    moves = ([], [])
    pending = deque(states)
    while pending:
        s = pending.popleft()
        for b in range(2):
            y = symbol(s, b)
            if y not in ids:
                ids[y] = len(states)
                states.append(y)
                pending.append(y)
            moves[b].append(ids[y])
    return states, moves


def layers(pattern):
    """Store just one word per image tuple at each depth.

    Each future suffix acts entirely on the tuple. A discarded word
    therefore cannot give us an otherwise inaccessible transformation.
    A 1 in the pattern forces a high symbol. A 0 leaves the choice open.
    """
    _, (low, high) = graph()
    current = {IDENTITY: 0}
    for i, bit in enumerate(pattern):
        after = {}
        for (a, b, c, d, e), w in current.items():
            if bit == "0":
                after.setdefault((low[a], low[b], low[c], low[d], low[e]), 2*w)
            after.setdefault((high[a], high[b], high[c], high[d], high[e]), 2*w+1)
        current = after
        yield {f: format(after[f], f"0{i+1}b") for f in OPERATIONS if f in after}


def solve(pattern):
    result = {}
    for result in layers(pattern):
        pass
    require(len(result) == len(OPERATIONS), "Incomplete layer")
    return result


@cache
def library():
    """At position 28, aim one state past the desired final state.
    The last four high symbols rotate back and expose the four U taps.
    """
    words = solve(QUIET[:28])
    return {f: words[tuple(ROTATE[q] for q in f)] + "1111" for f in OPERATIONS}


def offer(ops):
    book = library()
    return PREFIX + "".join(book[op] for op in ops)


def choose(select):
    return PREFIX + "".join(PASS if b else QUIET for b in select)


def decode(rx):
    start = len(PREFIX)
    require(len(rx) > start and (len(rx)-start) % 32 == 0, "Unframed samples")
    return [SIGNATURES.index(rx[j-4:j]) for j in range(start+32, len(rx)+1, 32)]


def trace(ops, select):
    q = 0
    for f, active in zip(ops, select, strict=True):
        if active:
            q = f[q]
        yield q


def tour():
    """Euler circuit. For each state pair (x,y), 5^4 maps f have f(x)=y."""
    pending = [list(reversed(OPERATIONS)) for _ in IDENTITY]
    path = [(0, None)]
    reverse = []
    while path:
        at, op = path[-1]
        if pending[at]:
            f = pending[at].pop()
            path.append((f[at], f))
        else:
            path.pop()
            if op is not None:
                reverse.append(op)
    return reverse[::-1]

def batches():
    """Route to the paused state when resuming the circuit on a fresh launch."""
    route = []
    state = 0
    for op in tour():
        if len(route) == (65535-len(PREFIX))//32:
            yield route
            route = [(state,)*5]
        state = op[state]
        route.append(op)
    if route:
        yield route
