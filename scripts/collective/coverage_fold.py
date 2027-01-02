"""Find a fixed phase for each (previous bit, still fully supplied).

Compare all ordered three-symbol tests with constant charges, then look
for a common closing word that measures count and number of runs. The
4-start search quotients out additive constants on each guard separately.
"""
from collections import defaultdict
from functools import cache
from itertools import product
import json

from streaming_wire_cases import require
from . import feedback
from .coverage import FOLD, REARM
from .ring import Ring


@cache
def pulses():
    states, moves = feedback.graph()
    ring = Ring(1)
    require(len(states) == 36, "Unexpected state count")

    def one(i, b):
        target = moves[b][i]
        end, _, price = ring.counted(str(b), states[i])
        require(end == states[target], "Disagreeing symbol recurrences")
        return target, *price

    return tuple(tuple(one(i, b) for i in range(36)) for b in (0, 1))


def trial(i, word):
    c = e = 0
    for bit in word:
        i, x, y = pulses()[int(bit)][i]
        c += x
        e += y
    return i, c, e


def markers(width):
    """All orientations. Require unchanged phases when supplied and a sticky miss."""
    for row in product(("00", "01", "11"), repeat=width):
        if "01" not in row:
            continue
        yes, no = map("".join, zip(*row, strict=True))
        pairs = defaultdict(list)
        for i in range(36):
            p, c, e = trial(i, yes)
            q, a, b = trial(i, no)
            if p == i and q != i and (a, b) == (c, e):
                if trial(q, yes) == trial(q, no) == (q, c, e):
                    pairs[c, e].append((i, q))
        for price, options in pairs.items():
            for (i, m), (j, n) in product(options, repeat=2):
                if len({i, j, m, n}) == 4:
                    yield yes, no, price, (i, j, m, n)


def coefficients(charges):
    """Weights of complete groups, runs, final bit after removing a common baseline."""
    a, b, c, d = charges
    return b-c, a-b+d-c, c-d


def determinant(c, e):
    x, y, _ = coefficients(c)
    u, v, _ = coefficients(e)
    return x*v-y*u


def closing(initial, horizon):
    """Require output phase to be the new complete/incomplete bit.

    Merging states that require different final phases is permanent.
    At a given depth each remaining triple (positions, C differences,
    E differences) has the same possible futures.
    """
    i, j, _, _ = initial
    search = {(initial, (0,)*4, (0,)*4): ""}
    maximum = 1
    for size in range(1, horizon+1):
        after = {}
        for (positions, c, e), prefix in search.items():
            for bit, table in enumerate(pulses()):
                p, a, b = zip(*(table[q] for q in positions), strict=True)
                if not set(p[:2]).isdisjoint(p[2:]):
                    continue
                u = tuple(x+y-a[-1] for x, y in zip(a, c, strict=True))
                v = tuple(x+y-b[-1] for x, y in zip(b, e, strict=True))
                after.setdefault((p, u, v), prefix+str(bit))
        maximum = max(maximum, len(after))
        require(maximum <= 400000, "Too many closing candidates")
        options = [(word, determinant(c, e)) for (p, c, e), word in after.items()
                   if p == (j, j, i, i) and determinant(c, e)]
        if options:
            return size, maximum, options
        search = after
    return None, maximum, []


def audit():
    for width in (1, 2):
        require(not list(markers(width)), "Unexpected shorter sticky test")
    cases = []
    for yes, no, price, initial in markers(3):
        size, peak, options = closing(initial, 18)
        cases.append(dict(supplied=yes, absent=no, price=price, phases=initial,
                          length=size, peak=peak, options=options))
    require(len(cases) == 4 and all(c["length"] in (None, 18) for c in cases),
            "Unexpected closure frontier")
    require(cases[0]["phases"] == (13, 20, 26, 5) and
            cases[0]["options"] == [(FOLD+REARM, -1)], "Changed candidate")
    return cases


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
