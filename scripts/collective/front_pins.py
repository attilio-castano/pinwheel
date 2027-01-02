"""Arrival profiles on smaller guards and reprogramming around unavailable slots."""
from streaming_wire_cases import require
from . import (arrival, booking, booking_panel, booking_pins, catalan, catalan_pins,
               cut_margin, cut_network, fronts, holds)


def masked(runner):
    rules = ((0, 1, 1, 1, 3), (0, 0, 1, 2, 2))
    target = catalan.meet(rules)
    cases = []
    for losses in (1, 2):
        n = cut_margin.duration(5, losses)
        ds = cut_margin.diagonals(5, losses)
        lost = []
        for s, edge in ds.items():
            if cut_margin.forbidden([ds[u] for u in lost]+[edge], losses) is None:
                lost.append(s)
        require(len(lost) == 4*losses, "Expected a full set of omissions")
        allowed = [{s.phase for s in ds if s.date == t and s not in lost} for t in range(n)]
        for repair in (False, True):
            prior = [{s.phase for s in ds if s.date == t} for t in range(n)]
            layout = cut_network.analyze(5, 0, allowed if repair else prior)
            words = [tuple(holds.days(5, (day & usable for day, usable in
                                           zip(layout.emit(f), allowed, strict=True)))) for f in rules]
            name = f"mask-{losses}-"+("repair" if repair else "stale")
            result = booking_panel.panel(runner, name, words)
            got = tuple(v-n for v in result["values"])
            stale = (0, 1, 1, 2, 2) if losses == 1 else (0, 1, 2, 3, 3)
            require(got == (target if repair else stale) and stale != target, "Unexpected response")
            result.update(omitted=[s.address for s in lost], diagonals=[ds[s] for s in lost],
                          repaired=repair, rules=rules, answer=got)
            cases.append(result)
    return cases


def route(runner, name, scheme, tables, *, ratio=1, panel=False):
    r = len(tables)
    h = scheme.horizon
    profiles = [tuple(arrival.profile(h, leg) for leg in row) for row in tables]
    words = [scheme.send(row) for row in profiles]
    # The oracle propagates all reachable times using raw departures.
    before = arrival.earliest(h, tables)
    expected = tuple(scheme.project(j, t) for j, t in enumerate(before))
    plan = booking.Plan((scheme.k+1)//2, 4*ratio)
    if panel:
        require(ratio == 1, "Panel needs aligned clocks")
        result = booking_panel.panel(runner, name, words)
        got = tuple(scheme.decode(v) for v in result["values"][:scheme.h])
        require(got == tuple(arrival.earliest(h, tables, s)[-1] for s in range(scheme.h)),
                "Wrong panel")
        result.update(arrivals=got)
    else:
        forward = tuple(i % ratio for i in range(r))
        back = tuple((3*i) % (plan.scale+1-ratio) for i in range(r))
        result = booking_pins.trial(runner, name, words, s=plan.scale,
                                    ratio=ratio, forward=forward, back=back)
        require(scheme.decode(result["decoded"]) == before[-1], "Wrong stop time")

    matches = []
    for rx, private in zip(result["rx"], profiles, strict=True):
        decisions = plan.selected(len(words[0]), ("0" if panel else "")+rx)
        route_times = scheme.read(decisions)
        require(route_times == expected, "Wrong sequence of arrivals")
        matches.append(tuple(j for j, f in enumerate(private)
                             if f[route_times[j]] == route_times[j+1] < h-1))
    for j, time in enumerate(expected[1:]):
        require(any(j in own for own in matches) == (time < h-1), "No local witness")
    alone = tuple(arrival.earliest(h, [t])[-1] for t in tables)
    result.update(times=tables, minima=scheme.minima, labels=scheme.h, full_labels=h,
                  legs=scheme.legs, dates=len(words[0]), base=scheme.origin, path=expected,
                  witnesses=matches, full_path=before, alone=alone)
    return result


def deadlines(runner):
    cases = []
    for bound, k, bits in ((10, 17, 1684), (2, 5, 91)):
        scheme = fronts.Route(11, (int(k == 5),)*8, bound, k)
        for canceled in (-1, 1):
            tables = catalan_pins.fixture(8, 8, canceled)
            tag = "express" if canceled == -1 else "cancel"
            result = route(runner, f"front-{k}-{tag}", scheme, tables)
            require(result["path"] == result["full_path"] and
                    result["path"][-1] == 8+int(canceled == 1) and result["bits"] == bits and
                    set(result["alone"]) == {10}, "Unexpected timetable result")
            cases.append(result)
    require(all(cases[i]["witnesses"] == cases[i+2]["witnesses"] for i in range(2)),
            "Changed witness sets")

    compact = fronts.Route(11, (1,)*8, 2, 5)
    cases.append(route(runner, "front-skew", compact, catalan_pins.fixture(8, 8), ratio=2))
    cases.append(route(runner, "front-panel", compact, catalan_pins.fixture(8, 3), panel=True))
    late = tuple((((2, 3),),)+row[1:] for row in catalan_pins.fixture(8, 3))
    early = route(runner, "front-too-late", compact, late)
    require(early["path"][1] == 10 and early["full_path"][1] == 3, "Missed deadline")
    cases.append(early)

    long = fronts.Route(67, (1,)*64, 2, 5)
    result = route(runner, "front-long", long, catalan_pins.fixture(64, 8, 29))
    require(result["path"][-1] == 65 and set(result["alone"]) == {66}, "Wrong long route")
    cases.append(result)
    return cases
