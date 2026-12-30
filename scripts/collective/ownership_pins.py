"""The ownership change, a wrong seven-term shortcut, and a five-cycle."""
from itertools import product

from streaming_wire_cases import require

from .count_pins import run
from .counting import decode
from .ownership import plan

TRIANGLE = ((0, 1), (1, 2), (2, 0))
DUPLICATE = TRIANGLE+((0, 1),)
FIVE = ((4, 3), (4, 0), (1, 0), (2, 1), (3, 2))


def literal(n, edges, tables):
    """Enumerate assignments independently using the original directed edges."""
    points = list(product(range(n), repeat=1+max(max(e) for e in edges)))
    return tuple("".join(t[x[u]*n+x[v]] for x in points)
                 for (u, v), t in zip(edges, tables, strict=True))


def play(runner, name, n, edges, inputs, *, direct=False, shortcut=False):
    design = plan(n, TRIANGLE if shortcut else edges)
    encoders = tuple(design.encoder(i) for i in range(len(design.edges)))
    if shortcut:
        encoders += (encoders[0],)
    reference = [literal(n, edges, tables) for tables in inputs]
    positions = design.direct if direct else design.positions
    rows = reference if direct else [
        tuple(e.encode(t) for e, t in zip(encoders, tables, strict=True)) for tables in inputs]
    report = run(runner, name, rows, linked=True)
    for case, tables, ref in zip(report["cases"], inputs, reference, strict=True):
        count = sum(all(t == "1" for t in point) for point in zip(*ref, strict=True))
        answers = [decode(t, positions) % 2 for t in case["stopped"]]
        require(all((a == count % 2) != shortcut for a in answers), "Graph prediction")
        case.update(tables=tables, count_direct=count, answers=answers)
    report.update(relations=edges, labels=n, positions=positions, direct=direct,
                  shortcut=shortcut, colors=design.colors,
                  xors=[0 if direct else e.xors for e in encoders])
    return report


def ownership(runner):
    cases = [("1111",)*3+("1110",), ("1111", "1001", "1001", "1110"),
             ("1111", "1001", "1001", "1101"), ("1111", "0110", "1001", "1101")]
    return [play(runner, "approve", 2, DUPLICATE, cases),
            play(runner, "approve-wrong", 2, DUPLICATE, cases[:1], shortcut=True)]


def ownership_large(runner):
    tables = ("1000110101011000", "1111111000111000", "1110110111111000",
              "1110110110110111", "0001110110000110")
    cases = [tables, (*tables[:-1], tables[-1][:-1]+"1")]
    fast = play(runner, "join-961", 4, FIVE, cases)
    slow = play(runner, "join-1024", 4, FIVE, cases, direct=True)
    for p in (fast, slow):
        a, b = p["cases"]
        require([a["count_direct"], b["count_direct"]] == [64, 73] and
                a["rows"][:-1] == b["rows"][:-1] and a["rows"][-1] != b["rows"][-1],
                "Last edge mutation")
    require(sum(fast["xors"]) == 266 and fast["wall"] < slow["wall"], "No net clock saving")
    return [fast, slow]
