"""Execute admission graphs on an unchanged network of offers and guards."""
from dataclasses import replace

from streaming_wire_cases import require

from .admissions import Jobs, pairs, path
from .arbitration_pins import ORIGIN, exercise, paired
from .inhibition import Mask, Tape
from .inhibition_raw import simulate


def submit(runner, name, g, *, neutral=False, listen=False):
    c, r = g.verify(neutral)
    report = exercise(runner, "admit-"+name, c, r, request=c.request, listen=listen)
    grant, first = g.schedule()
    dates = report["stops"][2*c.teams:2*c.teams+g.n]
    stamps = [divmod(t-ORIGIN-c.clear-4, 12) for t in dates]
    require(stamps == [(j, 0) for j in first], "Earliest private conflicts")
    report.update(granted=grant, first_blocker=first, jobs=g.n, neutral=neutral,
                  graph_bits=pairs(g.n), requests=g.requests, admitted=grant.bit_count())
    return report


def admissions_small(runner):
    a = submit(runner, "single", Jobs((0,), 0), listen=True)
    b = submit(runner, "mixed", Jobs((0, 1, 3, 4, 5, 9), 47), listen=True)
    c = submit(runner, "neutral", Jobs((0, 1, 3, 4, 5, 9), 47), neutral=True, listen=True)
    require(a["captured"] == "00" and b["captured"] == c["captured"] and
            b["first_blocker"] == c["first_blocker"], "Unexpected neutral effect")
    return [a, b, c]


def admissions_controls(runner):
    seq = []
    for teams in (2, 3):
        c = Tape(teams, (Mask(1, 3), Mask(3, 0), Mask(3, 0)), (0, 1, 2))
        r, = simulate(c)
        seq.append(exercise(runner, f"admit-renew-{teams}", c, r,
                            request=c.request, listen=True))
    require([r["captured"] for r in seq] == ["1010", "1000"], "Vacuous renewal")
    # A single request change. The graph, clock programs and their uploads are unchanged.
    a = submit(runner, "req-1", path(5))
    b = submit(runner, "req-0", replace(path(5), requests=30))
    paired(a, b, 3*5+1, 1 << 63)
    require(a["answer"] == 1 and b["answer"] == 0, "Request parity")
    return seq+[a, b]


def compare(runner, n):
    a, b = (submit(runner, f"path-{n}-{i}", path(n, bool(i))) for i in range(2))
    paired(a, b, 1, 1 << 62)
    require(a["granted"] ^ b["granted"] == (1 << n)-2, "Incomplete edge cascade")
    require(b["admitted"] == a["admitted"]+(1-n % 2), "Wrong cardinalities")
    return [a, b]


def admissions_pilot(runner):
    # For odd n every later decision changes with no change in the number admitted.
    return compare(runner, 5)+compare(runner, 16)


def admissions_panel(runner):
    reports = compare(runner, 256)
    for r in reports:
        require(r["wall"] == 8523 and r["edges"] == 774*8523 and
                2*r["wall"] < r["graph_bits"], "One-batch comparison")
    return reports
