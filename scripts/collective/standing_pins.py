"""Public-pin replay of the standing sort and independent listeners.

The full trace of the shared wire includes the clearing slot and the
drains. The disabled port in the comparison of three listener programs
keeps the last relay pulse fixed as the monitors change their charges.
"""

from hashlib import sha256

from streaming_wire_cases import require

from .arbitration_pins import paired
from .duplex_pins import exercise
from .duplex_raw import simulate
from .standing_cases import market, ranks64, small, trio
from .standing_trials import broken


def play(runner, name, case, **kw):
    tape = case.contest.tape()
    raw = simulate(tape, **kw)
    expected = case.check(tape, raw, kw.get("marker_lag", 0))
    report = exercise(runner, "standing-"+name, tape, raw, **kw)
    report.update(expected, wire=sha256(raw.bus).hexdigest())
    return report


def standing_small(runner):
    return [play(runner, name, case) for name, case in small()]


def changed(xs, ys):
    return [j for j, (x, y) in enumerate(zip(xs, ys, strict=True)) if x != y]


def standing_trio(runner):
    base = play(runner, "base", trio())
    reports = [base]
    for name, port, mask in (("drive", 4, 8), ("test", 6, 1)):
        # Row 2, bit 3 occupies letters 60..65 in the private TX.
        edit = play(runner, name, trio(name))
        paired(base, edit, port, mask)
        for key in ("wire", "policy", "select", "hits", "sample", "answer", "votes", "ranks"):
            require(base[key] == edit[key], f"Changed {key} with {name}")
        require(changed(base["dates"], edit["dates"]) == [port] and
                changed(base["results"], edit["results"]) == [port-4], "Wrong recipient")
        reports.append(edit)
    return reports


def standing_controls(runner):
    runs = []
    for name, t, u in broken():
        a, b = simulate(t), simulate(u)
        x, y = a.check(t), b.check(u)
        require((x == y and changed(a.dates, b.dates) == [4]) if name == "retire" else x != y,
                "Missing negative control "+name)
        for i, (tape, raw) in enumerate(((t, a), (u, b))):
            report = exercise(runner, f"standing-{name}-{i}", tape, raw)
            report.update(broken=bool(i), correct_count=x)
            runs.append(report)
    return runs


def enabled(runner, name, example, port):
    pair = [play(runner, f"{name}-{j}", example(bool(j))) for j in range(2)]
    paired(*pair, port, 1 << 61)
    a, b = pair
    require([a["answer"], b["answer"]] == [0, 1] and b["sample"] == a["sample"]+4 and
            b["winners"][1:] == a["winners"], "Wrong availability response")
    for key in ("ranks", "results"):
        require(changed(a[key], b[key]) == list(range(len(a[key]))), f"Unchanged {key}")
    return pair


def standing_rank(runner):
    return enabled(runner, "rank", ranks64, 63)


def standing_market(runner):
    return enabled(runner, "market", market, 31)
