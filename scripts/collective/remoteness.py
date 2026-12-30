"""Order-reversing feedback on a directed graph.

In normal play the player with no move loses, infinite play draws,
and either player prefers a faster win or a slower loss. Each vertex
has one integer label. Nonnegative labels are the optimal number of
moves. Even means loss, odd means win. No cycles need to be unrolled
in the independent solver.
"""
from heapq import heapify, heappop, heappush
from itertools import product

from streaming_wire_cases import require

DRAW = -1
OFF = -2


def size(graph):
    m = len(graph)
    require(m > 0 and all(len(set(row)) == len(row) and
                          all(type(w) is int and 0 <= w < m for w in row) for row in graph),
            "Expected a nonempty directed graph with distinct moves")
    return m


def retrograde(graph, active):
    """Independent reference. Resolve the closest known terminal first."""
    todo = [0]*len(graph)
    result = [DRAW if live else OFF for live in active]
    parents = [[] for _ in graph]
    for v, row in enumerate(graph):
        if active[v]:
            for w in row:
                if active[w]:
                    todo[v] += 1
                    parents[w].append(v)
    terminal = [(0, v) for v, live in enumerate(active) if live and not todo[v]]
    for _, v in terminal:
        result[v] = 0
    heapify(terminal)
    while terminal:
        d, w = heappop(terminal)
        for v in parents[w]:
            if result[v] != DRAW:
                continue
            if d % 2:
                # This move would give the opponent a win. The last such
                # resolution also gives the longest delay among all moves.
                todo[v] -= 1
                if todo[v]:
                    continue
            result[v] = d+1
            heappush(terminal, (d+1, v))
    return tuple(result)


def check_moves(graph, active, labels):
    """Check neighboring labels and choose one optimal move per position."""
    choices = []
    for row, live, d in zip(graph, active, labels, strict=True):
        if not live:
            require(d == OFF, "Unmarked withdrawal")
            choices.append(None)
            continue
        moves = [(labels[w], w) for w in row if active[w]]
        lose = [pair for pair in moves if pair[0] >= 0 and pair[0] % 2 == 0]
        draws = [pair for pair in moves if pair[0] == DRAW]
        if lose:
            prev, choice = min(lose)
            require(d == prev+1, "Wrong shortest win")
        elif draws:
            _, choice = min(draws)
            require(d == DRAW, "Wrong draw")
        else:
            prev, choice = max(moves, default=(-1, None))
            require(d == prev+1, "Wrong longest loss")
        choices.append(choice)
    return tuple(choices)


def step(graph, permits, state):
    return tuple(on and not any(state[w] for w in pred)
                 for pred, on in zip(graph, permits, strict=True))


def history(graph, permissions, initial=None):
    state = initial if initial is not None else (False,)*len(graph)
    output = []
    for permits in permissions:
        state = step(graph, permits, state)
        output.append(state)
    return tuple(output)


def read(count, samples):
    """Decode one wire knowing the horizon and the number of active ticks."""
    require(0 <= count <= samples and samples > 0, "Hit count outside the measurement")
    if count == 0:
        return OFF
    if count == (samples+1)//2:
        return DRAW
    if count < (samples+1)//2:
        return 2*count-1
    return 2*(samples-count)


def bit(d, t):
    if d == OFF:
        return False
    return bool((t if d == DRAW else min(t, d+1)) % 2)


def solve(graph, active, *, extra=0):
    """One count per vertex. Check the entire orbit, including later ticks."""
    m = len(graph)
    n = m+1+extra
    states = history(graph, (active,)*(n+2))
    labels = tuple(read(sum(line), n) for line in zip(*states[:n]))
    require(labels == retrograde(graph, active), "Wrong remoteness")
    require(all(tuple(bit(d, t) for d in labels) == row for t, row in enumerate(states, 1)),
            "Lossy recording")
    return labels, check_moves(graph, active, labels)


def graphs(m):
    moves = [tuple(j for j in range(m) if mask >> j & 1) for mask in range(1 << m)]
    yield from product(moves, repeat=m)


def survey(m):
    """Visit one arena at a time including loops, terminal nodes and withdrawals."""
    active_sets = tuple(product((False, True), repeat=m))
    histogram = [0]*(m+2)
    seen = 0
    for graph in graphs(m):
        for active in active_sets:
            labels, _ = solve(graph, active)
            for d in labels:
                histogram[d+2] += 1
            seen += 1
    require(all(histogram) and sum(histogram) == m*seen, "Missing outcome")
    return dict(width=m, cases=seen, by_label=histogram)


if __name__ == "__main__":
    for width in range(1, 5):
        print(survey(width), flush=True)
