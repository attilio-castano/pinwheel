"""Connected clock and pin checks for rule composition and switching carriers."""
from streaming_wire_cases import require

from . import arrival, booking, booking_panel, booking_pins, catalan


def fold(rows):
    layers = tuple(map(catalan.meet, zip(*rows, strict=True)))
    y = tuple(range(len(layers[0])))
    for layer in layers:
        y = catalan.then(y, layer)
    return y


def rule_panel(runner, name, rows):
    k, depth = len(rows[0][0]), len(rows[0])
    frames = catalan.chain(k, depth)
    word = [catalan.encode(frames, row) for row in rows]
    report = booking_panel.panel(runner, name, word)
    expected = fold(rows)
    answer = tuple(catalan.answer(frames, report["values"], i) for i in range(k))
    require(answer == expected, "Wrong rule composition")
    trace = [k-1]
    for layer in zip(*rows, strict=True):
        trace.append(min(f[trace[-1]] for f in layer))
    plan = booking.Plan((k+1)//2)
    for rx in report["rx"]:
        selected = plan.selected(len(word[0]), "0"+rx)
        require(catalan.inspect_path(frames, selected) == tuple(trace), "Rule path")
    report.update(rules=rows, answer=answer, path=trace)
    return report


def rules_series(runner):
    a, b = (0, 1, 1, 1, 3), (0, 0, 1, 2, 2)
    unit = tuple(range(5))
    left = ((a, unit), (unit, b))
    right = ((unit, a), (b, unit))
    simultaneous = ((a,), (b,))
    reports = [rule_panel(runner, "semiring-ab", left),
               rule_panel(runner, "semiring-ba", right),
               rule_panel(runner, "semiring-min", simultaneous)]
    require(reports[0]["answer"] != reports[1]["answer"], "Expected order dependence")
    # Holding the answers of each individual sender cannot reveal the switch.
    require(reports[0]["answer"] != reports[2]["answer"], "Weak mixed-path example")
    return reports


def fixture(legs, providers, cancel=-1):
    """An express and a later offer on each leg. Others have no service."""
    def offers(i, j):
        result = []
        if i == j % providers and j != cancel:
            result.append((j, j+1))
        if i == (j+1) % providers:
            result.append((j+1, j+2))
        return tuple(result)

    return tuple(tuple(offers(i, j) for j in range(legs)) for i in range(providers))


def transfer(runner, name, h, timetables, *, ratio=1, bound=None, panel=False):
    r, legs = len(timetables), len(timetables[0])
    q = arrival.Route(h, h-1 if bound is None else bound, legs)
    profiles = [tuple(arrival.profile(h, departures) for departures in row) for row in timetables]
    words = [q.send(row) for row in profiles]
    expected = arrival.earliest(h, timetables)
    scale = 4*ratio
    p = booking.Plan((q.k+1)//2, scale)

    if panel:
        require(ratio == 1, "Panel uses aligned clocks")
        result = booking_panel.panel(runner, name, words)
        endpoints = tuple(q.decode(x) for x in result["values"][:h])
        require(endpoints == tuple(arrival.earliest(h, timetables, x)[-1] for x in range(h)),
                "Wrong arrival profile")
        result.update(arrivals=endpoints)
    else:
        forward = tuple(i % ratio for i in range(r))
        back = tuple((3*i) % (scale+1-ratio) for i in range(r))
        result = booking_pins.trial(runner, name, words, s=scale, ratio=ratio, forward=forward, back=back)
        require(q.decode(result["decoded"]) == expected[-1], "Wrong BUSY result")

    path, witnesses = None, []
    for rx, local in zip(result["rx"], profiles, strict=True):
        events = p.selected(len(words[0]), ("0" if panel else "")+rx)
        path = q.read(events)
        require(path == expected, "RX and route oracle differ")
        witnesses.append(q.matching(local, path))

    for j, y in enumerate(path[1:]):
        require(any(j in w for w in witnesses) == (y < h-1), "Missing offer")
    alone = tuple(arrival.earliest(h, [t])[-1] for t in timetables)
    result.update(times=timetables, labels=h, max_delay=q.bound, legs=q.legs,
                  dates=len(words[0]), base=q.origin, path=path, witnesses=witnesses, alone=alone)
    return result


def itineraries(runner):
    cases = [transfer(runner, "route-switch", 5, fixture(2, 3), panel=True),
             transfer(runner, "route-skew", 6, fixture(3, 3), ratio=2)]
    for cancel in (-1, 1):
        name = "route-eight" if cancel < 0 else "route-cancel"
        report = transfer(runner, name, 11, fixture(8, 8, cancel))
        require(all(t == 10 for t in report["alone"]) and report["path"][-1] == 8+int(cancel >= 0),
                "Expected to require switching")
        cases.append(report)
    missing = tuple((row[0], (), row[2]) for row in fixture(3, 3))
    blocked = transfer(runner, "route-blocked", 6, missing)
    require(blocked["path"] == (0, 1, 5, 5), "Missing link")
    cases.append(blocked)

    # Every sender can move the query one or two labels ahead.
    def offers(fast):
        return tuple((t, t+fast) for t in range(6-fast))

    group = ((offers(1), offers(2), offers(1)), (offers(1), offers(1), offers(2)))
    tight = transfer(runner, "route-bounded", 7, group, bound=2, panel=True)
    require(tight["path"] == (0, 1, 2, 3) and tight["witnesses"] == [(0, 2), (0, 1)], "Tie")
    cases.append(tight)
    return cases
