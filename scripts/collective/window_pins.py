"""Skew tests for the cold four-endpoint veto."""
from dataclasses import asdict

from streaming_wire_cases import require

from .bank import Tap
from .compatibility import Roles
from .final_pins import check_run, distributed
from .window import Window


def wiring(w):
    result = []
    for i, delays in enumerate(w.delays):
        line = tuple(Tap(4*j+h, h, d) for j, d in enumerate(delays) for h in (0, 1))
        o = 4*i
        y = (Tap(o+1, 0), Tap(o, 2), Tap(o+1, 2))
        result.extend([((), ()), ((Tap(o+2, 0),), ()),
                       (line, y), (line, (Tap(o, 1),))])
    return tuple(result)


def run(runner, name, w, cases, *, control=False):
    def model(c, first):
        if control:
            require(w.skew() == w.c+1, "Wrong control skew")
            return w.ticks(c, first)
        return w.predict(c, first)

    report = check_run(runner, name, cases, w.programs(), wiring(w), w.phases, w.period,
                       w.deadline, model)
    report.update(window=asdict(w), skew=w.skew())
    return report


def windows(runner):
    results = []
    for c in (1, 2, 3):
        # Sample one direction c clocks earlier and the other c later.
        w = Window(c, (0, c), ((c, 0), (0, c)))
        cases = [("2", "0"), ("0", "2"), ("0", "1"), ("1", "0"),
                 ("020", "202"), ("0"*65, "2"*64+"1"), ("2"*65, "0"*65)]
        results.append(run(runner, f"skewed-{c}", w, list(map(Roles, cases))))
    return results


def window_controls(runner):
    results = []
    for c in (1, 2, 3):
        w = Window(c, (0, 0), ((0, c+1), (0, 0)))
        outside = [Roles(("0", "2")), Roles(("1", "0"))]
        report = run(runner, f"skewed-late-{c}", w, outside, control=True)
        require([q["rx"] for q in report["cases"]] == [["0", "0"], ["1", "0"]],
                "Expected false veto and split vote")
        results.append(report)
    return results


def staggered():
    """A mix of early, on-time and late data. Last party launches late."""
    when = tuple(int(i % 2 == 0) for i in range(31))
    delays = tuple(tuple((i+2*j) % (2+a-b) for j, b in enumerate(when))
                   for i, a in enumerate(when))
    return Window(1, when, delays)


def staggered_crossover(runner):
    report = run(runner, "all-skewed", staggered(), [distributed()])
    require(report["wall"] == 18954 and report["cases"][0]["rx"] == ["0"]*31,
            "Expected a unanimous veto within the cold budget")
    return [report]
