"""Run a bounded subscription trial with PYTHONPATH=scripts python3.12 -B
-m collective.subscription_trials MODE. The independent decoder tests
publications directly. The pulse trial uses the dispatch compiler.
"""

import argparse
import json
from dataclasses import replace
from hashlib import sha256
from itertools import product

from streaming_wire_cases import require

from .duplex_raw import simulate
from .opportunity_cases import cascade
from .opportunity_trials import edited
from .subscriptions import SPACE, Roster, bit, boundary, centers, groups, layer_prices, neighbors, willing


def listeners(roster, word, consent):
    gates = roster.broadcast(word, consent)
    return tuple(i for i in range(len(roster.entries))
                 if all(r.tests[i] is None or r.tests[i] & r.signal for r in gates))


def options(r):
    """All off, then all granted. With fixed words each listener is independent."""
    return ((False,)*len(r.entries), tuple(y is not None for x, y in r.entries))


def calls(r):
    off, on = options(r)
    all_off, all_on = (r.broadcast((0,)*len(r.widths), mask) for mask in (off, on))
    count = 0
    for i in range(len(r.entries)):
        word = r.call(i)
        for rows in (all_off, all_on):
            received = [j for j in range(len(r.entries))
                        if all(g.tests[j] is None or g.tests[j] & b
                               for g, b in zip(rows, word, strict=True))]
            require(received == [i], "Ambiguous call")
            count += len(r.entries)*len(word)
    return count


def packing():
    """All 405 addresses, the entire curve, group calls in both local states."""
    stars = tuple(centers())
    all_words = tuple(x for y in stars for x in (y, *neighbors(y)))
    require(len(stars) == 45 and len(all_words) == len(set(all_words)) == 405 and
            set(all_words) == set(SPACE.layer()), "Not a radius-one partition")
    for g in range(46):
        r = groups(g)
        require(r.price == 25 and len(r.entries) == 405-g and len(r.grants) == 8*g,
                "Off frontier")
    costs = 0
    for g in (0, 5, 45):
        r = groups(g)
        costs += calls(r)
        off, on = options(r)
        for y in stars[:g]:
            word = tuple(map(bit, y))
            target = tuple(i for i, (_, b) in enumerate(r.entries) if b == y)
            require(not listeners(r, word, off) and listeners(r, word, on) == target and
                    len(target) == 8, "Center mismatch")
        costs += 2*g*len(r.entries)*5
    r = groups(5)
    off, on = options(r)
    require(not listeners(r, (1,)*5, off) and listeners(r, (1,)*5, on) == r.grants,
            "Aggregate call failed")
    # Deliberately assign the spare to an ordinary participant too.
    broken = Roster(r.widths, r.entries+((stars[0], None),))
    collision = listeners(broken, broken.call(400), options(broken)[1])
    require(len(collision) == 9 and 400 in collision, "Expected nine responses")
    return dict(groups=len(stars), checked=costs, singletons=405+400+360, collision=collision,
                aggregate=r.grants)


def pulse_limit():
    """Each publication is equivalent to putting the highs first in each row."""
    widths = SPACE.widths
    maxima = {}
    gaps = {}
    limit = 0
    for sizes in product(range(4), repeat=5):
        z = boundary(widths, sizes)
        upper = layer_prices(widths, sizes)[1]
        limit = max(limit, upper)
        if z != upper:
            gaps[tuple(sorted(sizes))] = [z, upper]
        maxima.setdefault(z, []).append(sizes)
    best = max(maxima)
    require(best == limit, "Unresolved common-call capacity")
    first = maxima[best][0]
    r, word = willing(widths, first)
    off, on = options(r)
    require(len(r.entries) == best and not listeners(r, word, off) and
            listeners(r, word, on) == r.grants, "Same-call capacity")
    totals = calls(r)
    return dict(limit=best, gaps=sorted(gaps.items()), checked=totals, optimal=len(maxima[best]), first=first,
                shapes=sorted(set(tuple(sorted(s)) for s in maxima[best])),
                counts={k: len(v) for k, v in maxima.items()})


def dispatch(yes, *, direct=False):
    """Forty volunteers among four hundred. Eight from different positions
    can win jobs. Change the first one's consent without changing its own call.
    """
    r = groups(5)
    team = r.grants
    x = cascade()
    order = (*team[:8], *(i for i in range(400) if i not in team[:8]))
    scores = [None]*400
    for i, j in enumerate(order):
        scores[j] = x.scores[i]
    consent = list(options(r)[1])
    consent[team[0]] = yes
    w = r.call(team[0]) if direct else (1,)*5
    return replace(x, gates=r.broadcast(w, tuple(consent)), scores=tuple(scores))


def pulses():
    budget = 0
    team = groups(5).grants
    reports = []
    for direct in (False, True):
        tapes = []
        runs = []
        for yes in (False, True):
            case = dispatch(yes, direct=direct)
            tape = case.program().tape()
            budget += tape.teams*tape.close
            require(budget <= 50_000_000, "Raw pulse budget")
            raw = simulate(tape)
            result = case.check(tape, raw)
            if direct:
                wanted = (team[0],)+(None,)*7
            else:
                wanted = team[:8] if yes else team[1:8]+(None,)
            require(result["hired"] == wanted and raw.answer == (yes and not direct),
                    "Wrong subscription decisions")
            runs.append(dict(sample=raw.sample, answer=raw.answer, jobs=wanted,
                             digest=sha256(raw.bus).hexdigest(),
                             exits=result["exit"], dates=raw.dates))
            tapes.append(tape)
        edits = edited(*tapes)
        require(len(edits) == 1 and edits[0][0] == team[0]+1, "Not a single consent edit")
        a, b = runs
        require((a["exits"] == b["exits"]) == direct and (a["digest"] == b["digest"]) == direct,
                "Incorrect effect of one grant")
        reports.append(dict(direct=direct, edits=edits, runs=runs))
    return dict(port_ticks=budget, reports=reports)


if __name__ == "__main__":
    tests = (packing, pulse_limit, pulses)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=[f.__name__ for f in tests])
    mode = parser.parse_args().mode
    print(json.dumps(next(f for f in tests if f.__name__ == mode)(), sort_keys=True))
