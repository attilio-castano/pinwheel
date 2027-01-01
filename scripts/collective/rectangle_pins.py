"""Replay two-row eligibility in the same packet as the coincidence meter."""

from hashlib import sha256

from streaming_wire_cases import require

from . import axes_trials, rectangle_trials
from .arbitration_pins import paired
from .duplex_pins import exercise
from .duplex_raw import simulate
from .rectangles import inner


def play(runner, check, name, p, x, y, extra):
    board = p.panel(x, y, extra)
    tape = board.tape()
    raw = simulate(tape)
    observed = check(name, p, x, y, extra, board, tape, raw)
    report = exercise(runner, "rect-"+name, tape, raw)
    report.update(observed, wire=sha256(raw.bus).hexdigest())
    return report


def compare(runner, rows, check):
    results = [play(runner, check, *args) for args in rows]
    for a, b in zip(results[::2], results[1::2], strict=True):
        paired(a, b, 2, 1 << 61)
        require(a["winners"][0] == b["winners"][0] and a["winners"][1] != b["winners"][1] and
                (a["answer"], b["answer"]) == (0, 1), "Wrong challenger")
    return results


def rectangle_small(runner):
    # Keep both public bits on the two-bit fault, even though only B is wrong.
    rows = [v for v in axes_trials.examples() if v[0].startswith("corner-")]
    result = [play(runner, axes_trials.checked, *args) for args in rows]
    for v in rectangle_trials.examples():
        if v[0] == "hybrid" or v[0].startswith(("neq-", "mixed-8-")):
            result.append(play(runner, rectangle_trials.evaluate, *v))
    return result


def rectangle_costs(runner):
    rows = [r for r in rectangle_trials.examples() if r[0].startswith(("dual-2-", "single-2-"))]
    result = [play(runner, rectangle_trials.evaluate, *r) for r in rows]
    require([r["answer"] for r in result] == [0, 1, 0, 1], "Table mismatch")
    return result


def rectangle_gain(runner):
    rows = [r for r in rectangle_trials.examples() if r[0].startswith("winner-")]
    base = compare(runner, rows, rectangle_trials.evaluate)
    rows = [r for r in axes_trials.examples() if r[0].startswith("gain-")]
    shorter = compare(runner, rows, axes_trials.checked)
    for a, b in zip(base, shorter, strict=True):
        require(a["input"] == b["input"] and a["offers"] == b["offers"] and
                a["active"] == b["active"]+2 and a["teams"] == b["teams"]+2,
                "Compressed program changed the result or failed to save two of each")
    return base+shorter


def rectangle_zero(runner):
    # Pooling the zero flag changes the individual votes on purpose.
    out = []
    for name, p, x, y, extra in axes_trials.examples():
        if name != "axes-15-255":
            continue
        a = play(runner, rectangle_trials.evaluate, "separate-zero", inner(8, 1, "dual"),
                 x, y, extra)
        b = play(runner, axes_trials.checked, name, p, x, y, extra)
        require(a["offers"] == b["offers"] and sum(a["bits"]) != sum(b["bits"]),
                "Missing local difference")
        out.extend([a, b])
    require(len(out) == 2, "Missing zero pair")
    return out
