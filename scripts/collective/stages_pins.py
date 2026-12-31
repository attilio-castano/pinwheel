"""Calendar cases from local ballots, clocked senders and unmodified observers."""
from dataclasses import asdict

from streaming_wire_cases import require

from . import sample_line_pins as pins
from .stages import Calendar, resolve


def trial(runner, name, grid, rows, lags=None, *, wrong=None):
    expected = grid.answer(rows)
    words = tuple(grid.encode(w) for w in rows)
    lags = (0,)*len(rows) if lags is None else lags
    out = pins.trial(runner, "stages-"+name, words, lags, grid.rates, grid.credits, 4*grid.size)
    answer = grid.read(*out["relative"])
    if wrong is None:
        require(max(lags) <= 1 and expected == answer, "Wrong optimum")
        c, _, m = answer
        require(out["hits"] == (grid.size-c, grid.frames-m//grid.stride), "Wrong prices")
        for t, v in zip(out["relative"], (c, m), strict=True):
            require(0 <= t-4*v <= max(lags), "Excess timing carry")
    else:
        require(answer == wrong != expected, "Missing predicted skew error")
    out.update(grid=asdict(grid), expected=expected, answer=answer)
    return out


def stages_small(runner):
    return [trial(runner, suffix, Calendar(3, 3, pad), rows, lags)
            for suffix, pad, rows, lags in [
                ("blocked", False, ("111111111",), (1,)),
                ("open", False, ("000000000",), (1,)),
                ("end", False, ("000111001", "000001001"), (0, 1)),
                ("short", False, ("011110100", "000100001"), (1, 0)),
                ("padded", True, ("000000000",), (0,)),
                ("last", True, ("111110000", "111111000"), (1, 1)),
            ]]


def marginals(grid, word):
    k = grid.tasks
    return (tuple(word[i:i+k].count("1") for i in range(0, len(word), k)),
            tuple(word[j::k].count("1") for j in range(k)))


def distribute(word, owners, n):
    """An assigned sender can assert each veto. All others release."""
    return tuple("".join(x if owners[i % len(owners)] == j else "0"
                         for i, x in enumerate(word)) for j in range(n))


def switch(grid):
    k = grid.tasks
    require(k >= 2 and grid.frames >= 2, "Short switch")
    closed = "1"*(k*(grid.frames-2))
    return tuple(closed+x+"1"*(k-2)+x[::-1]+"0"*(k-2) for x in ("01", "10"))


def halves(grid):
    k, f = grid.tasks, grid.frames
    require(k % 4 == 0 and f >= 5 and f % 2 == 1 and not grid.pad, "Invalid half frames")
    a, b = "0"*(k//2)+"1"*(k//2), "1"*(k//2)+"0"*(k//2)
    n = f//2
    return ((a+b)*n+"1"*k, a*n+b*n+"1"*k)


def pair(runner, name, grid, words, owners, lags, scores, changes=None):
    ballots = [distribute(word, owners, len(lags)) for word in words]
    for rows, word in zip(ballots, words, strict=True):
        require(resolve(rows) == word, "Wrong vote assignment")
    for a, b in zip((*ballots[0], words[0]), (*ballots[1], words[1]), strict=True):
        require(marginals(grid, a) == marginals(grid, b), "Changed calendar totals")
    seq = [trial(runner, f"{name}-{j}", grid, rows, lags) for j, rows in enumerate(ballots)]
    edits = pins.paired(*seq)
    require(changes is None or edits == changes, "Unexpected number of changed packets")
    require(seq[0]["relative"][0]//4 == seq[1]["relative"][0]//4 and
            tuple(r["answer"][2] for r in seq) == scores, "Order comparison")
    for r in seq:
        r["changed_packets"] = edits
    return seq


def stages_controls(runner):
    rows = ("10", "10")
    seq = [trial(runner, f"skew-{i}", Calendar(2, 1), rows, (0, i),
                 wrong=(0, 0, 0) if i == 2 else None) for i in range(3)]
    for r in seq[1:]:
        require(r["programs"] == seq[0]["programs"] and r["packets"] == seq[0]["packets"],
                "Changed host reply")
    grid = Calendar(4, 7)
    return seq + pair(runner, "repeat", grid, halves(grid), (0, 1), (1, 1), (12, 4))


def stages_panel(runner):
    seq = []
    for pad in (False, True):
        grid = Calendar(16, 64, pad)
        # The final two frames put both changed tasks on sender zero.
        words = switch(grid)
        owners = tuple(range(16))*62 + (0, 0, *range(1, 15))*2
        seq.extend(pair(runner, "marked" if pad else "plain", grid, words, owners,
                        tuple(j % 2 for j in range(16)), (16, 1), 1))
    return seq


def stages_scale(runner):
    grid = Calendar(64, 1023)
    return pair(runner, "scale", grid, halves(grid), (0, 1), (0, 1), (32704, 64))
