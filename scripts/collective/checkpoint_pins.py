"""Pin-level controls and dispatch across two supply conventions."""

from hashlib import sha256

from streaming_wire_cases import require

from .arbitration_pins import paired
from .checkpoint_trials import evaluate, examples
from .duplex_pins import exercise
from .duplex_raw import simulate


def run(runner, name, panel):
    tape = panel.tape()
    raw = simulate(tape)
    observed = evaluate(name, panel, tape, raw)
    report = exercise(runner, "checkpoint-"+name, tape, raw)
    report.update(observed, wire=sha256(raw.bus).hexdigest())
    return report


def checkpoint_ranks(runner):
    cases = [run(runner, name, panel) for name, panel in examples() if name.startswith("ranks")]
    require([r["answer"] for r in cases] == [1, 1, 0, 1, 1, 1], "Missing reserve condition")
    require([r["offers"][0] for r in cases] == [1, 1, 1, 1, 3, 3], "Unexpected exposure")
    require(cases[1]["dates"][0] != cases[4]["dates"][0], "Ambiguity persists")
    return cases


def checkpoint_dispatch(runner):
    reports = {n: run(runner, n, a) for n, a in examples() if not n.startswith("ranks")}
    for mode in ("dispatch", "ordinary", "sealed"):
        a, b = reports[mode+"-0"], reports[mode+"-1"]
        paired(a, b, 8, 1 << 61)
        require(a["winners"] == b["winners"] and a["indices"] == b["indices"] and
                a["dates"][9:] == b["dates"][9:], "Changing the reserve changed a plan")
        require((mode == "sealed") == (a["offers"] == b["offers"]), "Wrong exposure")
        require(b["sample"] == a["sample"]+16*(mode == "dispatch"), "Wrong completion time")
    r, dup = reports["dispatch-1"], reports["duplicate"]
    require(r["winners"] == dup["winners"] and r["answer"] != dup["answer"],
            "A duplicate is not an extra class")
    return list(reports.values())
