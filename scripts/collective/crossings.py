"""Routes chosen by multiple owners without a common route table."""

from streaming_wire_cases import require

from . import path_cost, relation_pins
from .programs import binary
from .relation_rings import Rings


def severed(rings, depth, *, join=False):
    """All proper consecutive segments still have a path. Switch one entry.

    Internal vertices are divided into two nonempty banks by parity.
    Begin on the even side, finish on the odd side. Exactly the even→odd
    crossings are denied by one of the two owners. Else both permit.
    """
    require(rings.p >= 2 and rings.q >= 2 and depth >= 2, "Narrow test")
    stacks = [[], []]
    for b in range(depth):
        p, q = rings.shape(b)
        for owner, rows in enumerate(stacks):
            def allows(i, j):
                if (b > 0 and i % 2) or (b+1 < depth and not j % 2):
                    return True
                if join and (b, i, j) == (depth//2, 0, 1):
                    return True
                # Alternate responsibility for the missing edge.
                return owner != (i//2+j//2+b) % 2

            rows.append(binary(allows(i, j) for i in range(p) for j in range(q)))
    return tuple(map(tuple, stacks))


def run(runner, name, rings, seed, stacks, **timing):
    board, want = rings.check(seed, stacks)
    result = relation_pins.trial(runner, name, board, **timing)
    depth, owners = len(want), len(stacks)
    observed = rings.read(depth, owners, result["live"])
    require(want == observed, "Matrix product differs on the wire")
    shape = (rings.p,)+tuple(len(row) for row in want)
    result.update(shape=shape, owners=owners, lanes=len(rings.taps()), turns=rings.height,
                  payload=rings.p*rings.q*depth, answers=observed,
                  tx_bits=len(board.words())*(board.n+1))
    return result


def pair(runner, name, rings, depth, **timing):
    seed = range(rings.p)
    stacks = [severed(rings, depth, join=b) for b in (False, True)]
    x, y = ("".join(word for data in stack for word in data) for stack in stacks)
    require(sum(a != b for a, b in zip(x, y, strict=True)) == 1, "Not one bit")
    for stack in stacks:
        for side in stack:
            require(all("1" in w for w in rings.product(seed, (side,))), "Blocked alone")
        # Every proper consecutive subchain is covered by one of these two.
        require("1" in rings.product(seed, stack)[-2], "No long prefix")
        reverse = Rings(rings.q, rings.p, rings.lanes)
        require("1" in reverse.product(range(rings.q), tuple(s[1:] for s in stack))[-1],
                "No long suffix")
    closed, opened = [run(runner, name+suffix, rings, seed, stack, **timing)
                      for stack, suffix in zip(stacks, ("-cut", "-join"), strict=True)]
    require("1" not in closed["answers"][-1] and "1" in opened["answers"][-1], "Bad witness")
    require(all(closed[k] == opened[k] for k in ("wall", "commands", "nets", "programs", "links",
                "seed", "taps", "tx_bits", "payload")), "Changed apparatus")
    for row in closed, opened:
        row.update(serial_bits=path_cost.bits(row["shape"]))
    return [closed, opened]


def crossings(runner):
    return [
        *pair(runner, "crossings-one", Rings(5, 6, 1), 5, lag=4, skew=6, back=1),
        *pair(runner, "crossings-skew", Rings(3, 4, 5), 7),
        *pair(runner, "crossings-orbits", Rings(4, 6, 2), 4),
        run(runner, "crossings-seed", Rings(2, 3, 1), {1}, (
            ("000101", "011011", "011100"), ("110100", "010111", "100111"),
            ("110110", "011100", "100111"))),
    ]


def crossing_large(runner):
    rows = pair(runner, "crossing-large", Rings(15, 16, 60), 24, lag=4, skew=6, back=1)
    for row in rows:
        require(row["serial_bits"] == row["payload"] == 5760
                and row["wall"]*2 < row["serial_bits"], "Missing crossover")
    return rows
