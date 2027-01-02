"""Negative controls for the framed retry rule. No restrictions on the word shapes."""
from streaming_wire_cases import require
from .retry import ID, REVERSE, SWAP, effects


def prefixes(width):
    """Every possible injective prefix, keeping all five bills."""
    require(0 <= width <= 54, "This audit is sized for at most 54 frames")
    moves = tuple(x.__getitem__ for x in effects(5, width))
    rows = [{ID}]
    for _ in range(width):
        new = set()
        for x in rows[-1]:
            for step in moves:
                y = tuple(map(step, x))
                # Once two phases coincide, no common suffix can separate them.
                if len({z % 6 for z in y}) == 5:
                    new.add(y)
        rows.append(new)
    return moves, rows


def accepting(rows, target):
    """Any common miss count is allowed, separately at every width."""
    return [{y for y in (tuple(x+6*m for x in target) for m in range(n+1)) if y in layer}
            for n, layer in enumerate(rows)]


def possible(moves, rows, goals):
    """Backward viability through all widths at once, including stopping now."""
    viable = [set(layer) for layer in goals]
    for n in reversed(range(len(rows)-1)):
        after = viable[n+1]
        for x in rows[n]:
            if any(tuple(map(step, x)) in after for step in moves):
                viable[n].add(x)
    return viable


def shortest(width=54):
    """A necessary condition for a single library and an ordered library.

    Do not assume alignment, a fixed credit for different targets, or
    any particular number of runs of passing samples.
    """
    moves, rows = prefixes(width)
    first, second = accepting(rows, REVERSE), accepting(rows, SWAP)
    accepting_low = [(n, n-x[0]//6) for n, layer in enumerate(first) for x in sorted(layer)]
    if width >= 40:
        require(accepting_low[0] == (40, 32), "Unexpected reversal cost")
    else:
        require(not accepting_low, "Early reversal")
    left = possible(moves, rows, first)
    right = possible(moves, rows, second)
    both = {(ID, ID)}
    counts = [1]
    for n in range(1, width+1):
        after = set()
        for a, b in both:
            for i, j in ((0, 0), (0, 1), (1, 1)):
                u = tuple(map(moves[i], a))
                if u not in left[n]:
                    continue
                v = tuple(map(moves[j], b))
                if v not in right[n]:
                    continue
                if u in first[n] and v in second[n] and u[0]//6 == v[0]//6:
                    raise RuntimeError(f"Early balanced pair at width {n}")
                after.add((u, v))
        both = after
        counts.append(len(after))
    return dict(single=accepting_low, prefixes=sum(map(len, rows)),
                left=sum(map(len, left)), right=sum(map(len, right)), pairs=counts)
