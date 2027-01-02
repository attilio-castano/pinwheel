"""Count triangles or compute parity using the same two installed words."""
from itertools import product

from streaming_wire_cases import require

from .counting import decode, width
from .count_pins import run
from .triangles import count, costs, cyclic, literal, size


def graph(n):
    """Deterministic legs of different densities. No joint preprocessing."""
    def edge(i, j, role):
        x = i*19+j*43+i*j*13+19*role
        y = (i+47)*(j+1)+role*11
        return "1" if (x ^ y) % 29 < 12 else "0"
    return tuple("".join(edge(i, j, k) for i, j in product(range(n), repeat=2))
                 for k in range(3))


def last_flip(g):
    a, b, c = g
    return a, b, c[:-1]+str(1-int(c[-1]))


def play(runner, name, games, *, parity):
    encode = cyclic if parity else literal
    words = [tuple(encode(x, j) for j, x in enumerate(g)) for g in games]
    report = run(runner, name, words, linked=True)
    for g, case in zip(games, report["cases"], strict=True):
        n, k, exact = size(g[0]), width(case["rows"]), count(g)
        target = exact % 2 if parity else exact
        for stop in case["stopped"]:
            value = decode(stop, k)
            require((value % 2 if parity else value) == target, "Wrong distributed graph answer")
        case.update(graph=g, triangles=exact, parity=parity, output=target, positions=k,
                    local_xors=costs(n.bit_length()-1)["xors"] if parity else 0)
    return report


def triangles(runner):
    games = [("1111",)*3, ("1110",)*3, ("1001",)*3, graph(4), last_flip(graph(4))]
    return [play(runner, "tri-exact", games, parity=False),
            play(runner, "tri-parity", games, parity=True)]


def triangle_large(runner):
    g = graph(16)
    games = [g, last_flip(g)]
    direct = play(runner, "tri-4096", games, parity=False)
    small = play(runner, "tri-2401", games, parity=True)
    for result in (direct, small):
        x, y = result["cases"]
        require(x["rows"][:2] == y["rows"][:2] and x["rows"][2] != y["rows"][2],
                "A nonlocal encoder changed")
        require([x["triangles"], y["triangles"]] == [235, 236], "Edge mutation")
    wide = play(runner, "tri-16807", [graph(32)], parity=True)
    return [direct, small, wide]
