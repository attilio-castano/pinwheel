"""Connected examples of programmable revival. No call tests its input state in software."""
from dataclasses import replace

from streaming_wire_cases import require

from .arbitration_pins import ORIGIN, exercise, paired
from .inhibition import live, resolve
from .inhibition_raw import simulate
from .revival import Sequence


def run(runner, name, seq, *, listen=False):
    t, r = seq.verify()
    report = exercise(runner, "revival-"+name, t, r, request=t.request, listen=listen)
    dates = report["stops"]
    local = []
    for i in range(t.teams):
        a = dates[t.teams+i]-ORIGIN
        b = dates[2*t.teams+i]-ORIGIN
        remaining = (a-t.period-4)//4+(b-t.clear-4)//12
        require(remaining in (t.active, t.active-1), "Decoding final address")
        if remaining == t.active:
            local.append(i)
    require(local == [seq.path()[-1]], "Wrong private address")
    report.update(path=seq.path(), addresses=local, relays=seq.bill(),
                  live=[live(s.phase) for s in resolve(t)[0]], accept=seq.accept)
    return report


def revival_cycle(runner):
    # Each input row passes through empty, then full, exactly one slot apart.
    return [run(runner, f"cycle-{x}", Sequence(3, x, (((1, 2, 0), True),), 2),
                listen=True) for x in range(3)]


def revival_control(runner):
    seq = Sequence(3, 0, (((1, 2, 0), True),), 2)
    ok = run(runner, "solo", seq)
    t = replace(seq.lower(), teams=4)
    r, = simulate(t)
    bad = exercise(runner, "revival-held", t, r, request=t.request)
    require(ok["answer"] == 1 and bad["answer"] == 0, "Unnecessary helper failed to break map")
    return [ok, bad]


def revival_enable(runner):
    # The private programs do not depend on the vote. Only three S positions change.
    a, b = (run(runner, f"choice-{x}", Sequence(3, 0, (((1, 2, 0), bool(x)),), 2))
            for x in (0, 1))
    paired(a, b, 10, sum(1 << k for k in (60, 57, 54)))
    require(a["answer"] == 0 and b["answer"] == 1, "Disabled call moved the address")
    return [a, b]


def revival_series(runner):
    f = (1, 2, 0, 4, 3, 5, 6)
    g = (0, 2, 3, 4, 4, 3, 3)
    calls = tuple((f if i % 2 == 0 else g, i % 3 != 1) for i in range(13))
    return [run(runner, f"series-{x}", Sequence(7, x, calls, 21), listen=True)
            for x in (0, 6)]
