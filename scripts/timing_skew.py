"""Bound useful clock skew on the routed 8×4 without changing its layout.

Each retained path imposes x[dst] - x[src] <= available fs. Setup reverses
the direction of hold. Inputs and outputs share time origin zero. An early
input adds one other constraint with the nominal host offset on the right.
The graph replay supplies necessary inequalities and checks every proposed
answer again on all paths. Unreplayed variations are only screens.
"""
import argparse
from collections import namedtuple
import subprocess

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_crossing as crossing
import timing_derate as derate
import timing_graph as tg
import timing_networks as networks
import timing_phase as phase
import timing_proof as proof
import timing_slots as slots

SOLVER = tc.ROOT / ".lake/build/bin/timing_skew"
# The two scopes have different earliest arrivals. Alignment at the
# macro boundary is also required, independently of host timing.
SCOPES = ("macro", "row", "all")
Edge = namedtuple("Edge", "src dst stress scope")
# Extra fs on every family or only on mixed 6%. Step quantizes phases.
TESTS = {"zero": (False, 1), "stress": (False, 1), "balanced": (True, 1),
         "coarse": (False, 5000)}
BENCHMARKS = {}


def weighted(costs, target, uniform, step, scope="macro", offset=0):
    """Project to integer ticks and keep the strictest constraint for each directed pair."""
    require(step > 0 and scope in SCOPES, "Invalid phase step or scope")
    weights = {}
    for e, cost in costs.items():
        if e.scope not in ("macro", scope):
            continue
        room = cost + (0 if e.scope == "macro" else offset)
        ticks = (room - (target if uniform or e.stress else 0)) // step
        key = e.src, e.dst
        weights[key] = min(weights.get(key, (ticks, e)), (ticks, e))
    return [(e, ticks) for (ticks, e) in weights.values()]


def cycle(size, edges):
    """Find a violated cycle even when negative leaf phases are allowed."""
    delay = [0] * size
    prev = {}
    for _ in range(size):
        changed = None
        for e, room in edges:
            if delay[e.src] + room < delay[e.dst]:
                delay[e.dst] = delay[e.src] + room
                prev[e.dst] = (e, room)
                changed = e.dst
        if changed is None:
            return []
    for _ in range(size):
        changed = prev[changed][0].src
    path, i = [], changed
    while True:
        e, room = prev[i]
        path.append((e, room))
        i = e.src
        if i == changed:
            break
    require(sum(w for _, w in path) < 0, "Nonnegative cycle")
    return list(reversed(path))


def solve(size, edges, step):
    """Require a checked least nonnegative phase for the unshifted macro tests."""
    text = "".join(f"{e.src}\t{e.dst}\t{room}\n" for e, room in edges)
    proc = subprocess.run([SOLVER, str(size), "/dev/stdin"], input=text, text=True,
                          capture_output=True, timeout=120, check=True)
    status, *lines = proc.stdout.splitlines()
    require(status == "least" and len(lines) == size, "No checked least schedule: " + status)
    table = [tuple(map(int, line.split("\t"))) for line in lines]
    require([i for i, _ in table] == list(range(size)), "Different clock indices")
    values = [n for _, n in table]
    require(min(values) == values[0] == 0 and all(values[e.dst] - values[e.src] <= w for e, w in edges),
            "Infeasible clock schedule")
    # A lower bound for every positive delay must be attained along
    # a tight chain to a zero. A floating tight cycle cannot prove it.
    forced = {i for i, n in table if n == 0}
    while len(forced) != size:
        before = len(forced)
        for e, room in edges:
            if e.dst in forced and values[e.dst] - values[e.src] == room:
                forced.add(e.src)
        require(before < len(forced), "Clock delay above the least solution")
    return [v * step for v in values]


def optimum(size, costs, uniform, step):
    """Reduce the guard until no negative cycle remains. Prove the next fs fails."""
    target = 50000
    while True:
        witness = cycle(size, weighted(costs, target, uniform, step))
        if not witness:
            require(0 <= target < 50000, "No bounded nonnegative target")
            return target
        require(any(uniform or e.stress for e, _ in witness), "The fixed 5% profiles conflict")
        low, high = -1, target
        while high > low + 1:
            mid = (low + high) // 2
            if sum((costs[e] - (mid if uniform or e.stress else 0)) // step for e, _ in witness) < 0:
                high = mid
            else:
                low = mid
        require(low >= 0, "Impossible even at zero guard")
        target = low


def floor_offsets(costs, values, target, uniform):
    """Exact minimum offset for these phases. Check macro inequalities separately."""
    limits = {}
    for e, cost in costs.items():
        v = values[e.dst] - values[e.src] - cost + (target if uniform or e.stress else 0)
        limits[e.scope] = max(limits.get(e.scope, v), v)
    require(set(limits) == set(SCOPES), "Missing launch bounds")
    return limits


def plan(size, costs, name):
    uniform, step = TESTS[name]
    target = 0 if name == "zero" else optimum(size, costs, uniform, step)
    values = solve(size, weighted(costs, target, uniform, step), step)
    limits = floor_offsets(costs, values, target, uniform)
    require(limits["macro"] <= 0, "Invalid macro solution")
    return dict(target_fs=target, step_fs=step, uniform=uniform, delays_fs=values, limits_fs=limits)


def witnesses(size, costs, answer, name):
    g, step, uniform = answer["target_fs"], answer["step_fs"], answer["uniform"]
    tests = {s: (g, s, answer["limits_fs"][s] - 1) for s in ("row", "all")}
    if name != "zero":
        tests["guard"] = (g + 1, "macro", 0)
    result = {}
    for key, (target, scope, offset) in tests.items():
        path = cycle(size, weighted(costs, target, uniform, step, scope, offset))
        require(path, f"No signed-phase obstruction to {name} {key}")
        result[key] = [e for e, _ in path]
    if name == "coarse":
        conflict = cycle(size, weighted(costs, 0, False, 10000))
        require(conflict, "No obstruction on a 10 ps phase grid")
        result["ten"] = [e for e, _ in conflict]
    return result


def certificate(costs, schemes, paths, corrupt=False):
    """Give the kernel actual path inequalities with free signed phases in grid units."""
    out = ["import Pinwheel.Timing.UsefulSkew"]
    checks = []
    for name, groups in paths.items():
        result = schemes[name]
        uniform = result["uniform"]
        for key, path in groups.items():
            require(path and all(e.dst == f.src for e, f in zip(path, path[1:] + path[:1], strict=True)),
                    "Open cycle in timing proof")
            step = 10000 if key == "ten" else result["step_fs"]
            theorem = name + "_" + key
            checks.append(theorem)
            parameter = "" if key == "ten" else " (k : Int)"
            out.append(f"theorem {theorem} (p : Nat → Int){parameter}")
            for i, edge in enumerate(path):
                offset = "0" if edge.scope == "macro" else "k"
                require(edge.scope in ("macro", key), "Wrong launch scope")
                reserve = "k" if key == "guard" else str(result["target_fs"])
                if key == "ten" or not (edge.stress or uniform):
                    reserve = "0"
                out.append(f"    (h{i} : p {edge.dst} * {step} ≤ p {edge.src} * {step} + "
                           f"({costs[edge]}) + {offset} - {reserve})")
            if key == "ten":
                goal = "False"
            elif key == "guard":
                goal = "k ≤ " + str(result["target_fs"] - int(corrupt and name == "stress"))
            else:
                goal = f"({result['limits_fs'][key]} : Int) ≤ k"
            out.extend([f"    : {goal} := by omega", f"#print axioms {theorem}"])
    return "\n".join(out) + "\n", checks


def prove(costs, schemes, paths):
    source, checks = certificate(costs, schemes, paths)
    code, log = proof.kernel(source)
    expected = [f"'{t}' depends on axioms: [propext, Quot.sound]" for t in checks]
    require(code == 0 and log.strip().splitlines() == expected, "Unproved clock bounds: " + log[:1150])
    wrong, _ = certificate(costs, schemes, paths, True)
    status, error = proof.kernel(wrong)
    require(status and "omega could not prove" in error and error.count("error:") == 1,
            "Invalid clock bound accepted or unrelated error: " + error[:300])
    return {"ClockLimits.lean": source, "proof.log": log, "control.log": error}


def encode(names, costs):
    """Compact necessary inequalities only. Full results need independent propagation."""
    rows = ["\t".join(names)]
    for e, ticks in sorted(costs.items()):
        rows.append(f"{e.src}\t{e.dst}\t{int(e.stress)}\t{e.scope}\t{ticks}")
    return "\n".join(rows) + "\n"


def decode(text):
    first, *rows = text.splitlines()
    names = first.split("\t")
    require(len(names) == len(set(names)) == 776 and names[0] == "origin"
            and names[1:] == sorted(names[1:]) and all(k.startswith("clknet_") for k in names[1:]),
            "Wrong clock inventory")
    costs = {}
    for row in rows:
        src, dst, stress, scope, ticks = row.split("\t")
        e = Edge(int(src), int(dst), stress == "1", scope)
        require(stress in ("0", "1") and scope in SCOPES and e not in costs
                and 0 <= min(e.src, e.dst) <= max(e.src, e.dst) < len(names)
                and (e.src == 0 or scope == "macro"), "Invalid or repeated timing constraint")
        costs[e] = int(ticks)
    require({v for e in costs for v in (e.src, e.dst)} == set(range(len(names)))
            and {(e.stress, e.scope) for e in costs} == {(t, s) for t in (False, True) for s in SCOPES}
            and encode(names, costs) == text, "Incomplete or noncanonical clock table")
    return names, costs


def report_plan(name, answer):
    times = answer["delays_fs"]
    limits = answer["limits_fs"]
    print(f"{name:9} grid {answer['step_fs']:4} fs, reserve {answer['target_fs']:5} fs, "
          f"moved {sum(x > 0 for x in times)} leaves, latest {max(times)} fs, "
          f"offset floor row {limits['row']} fs, all {limits['all']} fs")


def analyze(text, fast):
    names, costs = decode(text)
    schemes, paths = {}, {}
    for name in TESTS:
        schemes[name] = plan(len(names), costs, name)
        paths[name] = witnesses(len(names), costs, schemes[name], name)
        report_plan(name, schemes[name])
    files = {} if fast else prove(costs, schemes, paths)
    return schemes, paths, files


def benchmark(name, fast=False):
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    file = name + "-leaves.tsv"
    file_record(folder, file, BENCHMARKS[name])
    return analyze((folder / file).read_text(), fast)[0]

def apply(raw, clocks, values):
    """Add a point shift only to the last clock edge per register.

    Match Q and both D transitions to one terminal and require separate
    terminal vertices. All shared prefixes keep their original widths.
    """
    phases, endpoints, parents = {}, set(), set()
    for line in raw.splitlines():
        if line.startswith("c\t"):
            parents.add(line.split("\t")[1])
        elif line.startswith(("l\t", "e\t")):
            f = line.split("\t")
            node = f[3] if f[0] == "l" else f[4]
            if node == "0":
                require(f[2][:-2] not in clocks, "Register with no capture or launch clock")
                continue
            reg = f[2][:-2]
            terminal = reg, ("Q" if f[0] == "l" else f[3])
            require(reg in clocks and terminal not in endpoints and phases.get(node, reg) == reg,
                    "Ambiguous clock connection")
            phases[node] = reg
            endpoints.add(terminal)
    require(len(phases) == len(clocks) == len(set(phases.values()))
            and not (parents & phases.keys())
            and endpoints == {(r, k) for r in clocks for k in ("Q", "0", "1")}, "Incomplete clock leaves")
    result = []
    for line in raw.splitlines(keepends=True):
        if line.startswith("c\t"):
            kind, prev, node, lo, hi = line.split("\t")
            if node in phases:
                inc = values[clocks[phases[node]]] * tg.FS
                line = f"{kind}\t{prev}\t{node}\t{int(lo)+inc}\t{int(hi)+inc}\n"
        result.append(line)
    return "".join(result)


def observations(table, clocks, values, pvt, model, spreads):
    """Undo the trial clock changes on every observed winner before charging any guard."""
    def leaf(pin):
        if pin.endswith(("/Q", "/D")):
            return clocks[pin[:-2]]
        return 0

    stress = model == "mixed6"
    guard = 0 if stress else 1000 if model == "mixed5" else 25000
    for line in table.splitlines():
        src, dst, pin, edge, h, q, s, other = line.split("\t")
        early, late = tb.changes(crossing.ZERO, (src, dst))
        for mode, raw, start in (("H", int(h) + early, q), ("S", int(s) + late, other)):
            a, b = leaf(start), leaf(pin)
            if mode == "S":
                a, b = b, a
            base = raw + (values[b] - values[a] - guard)*tg.FS
            label = pvt, model, mode, start, pin, edge
            yield Edge(a, b, stress, "macro"), (base, label)
            if mode == "H" and src in slots.PORTS:
                require(a == 0, "Host charge on internal clock")
                for scope, spread in spreads.items():
                    charge = spread[pvt, src][0][0] - 100000
                    yield Edge(a, b, stress, scope), (base + charge*tg.FS, label)


def evaluate(models, clocks, values, spreads):
    """Use the native timing frontiers to find new constraints after moving clock leaves."""
    costs, checks = {}, {}
    for (pvt, model), (raw, pins) in models.items():
        graph = apply(raw, clocks, values)
        result = crossing.native(["--partition", "/dev/stdin"], graph)
        tb.project(result.stdout, result.stderr, pins, ["edge"])
        worst = {}
        for e, item in observations(result.stdout, clocks, values, pvt, model, spreads):
            if e not in costs or item < costs[e]:
                costs[e] = item
            raw_bound, label = item
            key = e.scope + "-" + label[2]
            point = raw_bound + (values[e.src] - values[e.dst])*tg.FS, label
            worst[key] = min(worst.get(key, point), point)
        require(worst.keys() == {"macro-H", "macro-S", "row-H", "all-H"}, "Missing timing family")
        checks[pvt + "-" + model] = {k: [v, *label] for k, (v, label) in worst.items()}
        print("Propagated", pvt, model, *(p[0] // tg.FS for p in worst.values()), flush=True)
    return costs, checks


def ticks(evidence):
    return {edge: v // tg.FS for edge, (v, _) in evidence.items()}


def close(models, clocks, names, spreads, retain):
    """A schedule must survive fresh propagation on the full graph.

    The least solution on a subset stays least after adding any other
    paths it satisfies. Do not infer a pass from a nonnegative subset.
    """
    cache, collected, history = {}, {}, []
    initial = [0] * len(names)
    for name in ("original", *TESTS):
        for _ in range(20):
            previous = ticks(collected)
            choice = None if name == "original" else plan(len(names), previous, name)
            values = choice["delays_fs"] if choice else initial
            key = tuple(values)
            if key not in cache:
                print("Propagating", name, len(history), sum(v > 0 for v in values), "leaves", flush=True)
                cache[key] = evaluate(models, clocks, values, spreads)
            evidence, checks = cache[key]
            old = len(collected)
            for e, item in evidence.items():
                if e not in collected or item < collected[e]:
                    collected[e] = item
            record = dict(plan=name, constraints=len(collected), new_edges=len(collected) - old,
                          delays_fs=values, checks=checks)
            history.append(record)
            if not choice:
                retain(len(history), record)
                break
            limits = floor_offsets(ticks(evidence), values, choice["target_fs"], choice["uniform"])
            record.update(fresh_fs=limits, requested_fs=choice["limits_fs"])
            retain(len(history), record)
            if limits["macro"] <= 0:
                break
            require(previous != ticks(collected), "No new constraints after a miss")
        else:
            raise ValueError("Schedule did not converge")
    return collected, cache, history


# The prior replay independently reconstructed these graphs from the
# two resistance extractions and checked the full layout lineage.
REPLAY = "39db43bd20ede9fb04b8cb60da18c0c1138687a353adb624e12cb1f3f4c0a373"


def sources():
    import hashlib
    import timing_mixed as mixed

    replay = tb.directory("replay-pins-guard-03")
    file_record(replay, "report.json", REPLAY)
    record = read_json(replay / "report.json")
    file_record(tb.directory("views-guard-03"), "design.gds", record["gds"])

    def bound(tag, refs):
        folder = tb.directory(tag)
        file_record(folder, "report.json", refs[tag])
        return folder, read_json(folder / "report.json")

    review, _ = bound("guard-review-03", record["inputs"])
    clocks = phase.clock_leaves(tb.directory(record["attempt"]), review)
    names = ["origin", *sorted(set(clocks.values()))]
    require(len(names) == 776, "Unexpected number of clock leaves")
    ids = {name: i for i, name in enumerate(names)}
    clocks = {ff: ids[leaf] for ff, leaf in clocks.items()}
    _, full = bound("networks-guard-03", record["inputs"])
    base = bound("cert-guard-03", record["inputs"])
    alt = bound("cert-itf-guard-03", full["inputs"])
    require(full["solver"] == digest(tb.SOLVER), "Changed timing solver")
    models = {}
    for pvt in tc.PVT:
        graphs = {}
        for kind, (folder, report) in (("base", base), ("itf", alt)):
            for rc in tc.RC:
                key = "stock-" + rc + "-" + pvt
                file_record(folder / key, "graph.tsv", report["cases"][key]["graph"])
                graphs[kind, rc] = (folder / key / "graph.tsv").read_text()
        require(graphs["base", "MAX"] == graphs["itf", "MAX"], "MAX control changed")
        prior = mixed.envelope([graphs["base", rc] for rc in tc.RC])
        outer = mixed.envelope([derate.reweight(graphs["itf", rc], 5, terminal="enclose") for rc in tc.RC])
        joint = mixed.hull([prior, outer])
        pins = {line.split("\t")[2] for line in joint.splitlines() if line.startswith("e\t")}
        require(len(pins) == 6051, "Incomplete graph coverage")
        for rate in (5, 6):
            raw = derate.reweight(joint, rate)
            require(hashlib.sha256(raw.encode()).hexdigest() == full["graphs"][f"{rate}-{pvt}"],
                    "Different mixed graph")
            models[pvt, f"mixed{rate}"] = raw, pins
        for (kind, rc), raw in graphs.items():
            if (kind, rc) != ("itf", "MAX"):
                models[pvt, kind + rc] = raw, pins
    require(len(models) == 21, "Expected 15 distinct intact graph cases and six mixed cases")
    return models, clocks, names, record["gds"]


def experiment(out, create):
    models, clocks, names, gds = sources()
    solver = digest(SOLVER)
    samples = slots.benchmark()
    spreads = {k: slots.envelope(samples, k == "row") for k in ("row", "all")}
    latest = {k: min(3900000 - last[1] for _, last in spread.values()) for k, spread in spreads.items()}
    def retain(step, record):
        path = out / f"pass-{step}.json"
        if create:
            write(path, record)
        require(read_json(path) == record, "Changed intermediate timing pass")
        print("Checked pass", step, record["plan"], record.get("fresh_fs"), flush=True)

    evidence, cache, history = close(models, clocks, names, spreads, retain)
    text = encode(names, ticks(evidence))
    schemes, paths, files = analyze(text, fast=False)
    files["leaves.tsv"] = text
    winners = {}
    for name, answer in schemes.items():
        values = answer["delays_fs"]
        current, _ = cache[tuple(values)]
        fresh = floor_offsets(ticks(current), values, answer["target_fs"], answer["uniform"])
        require(fresh == answer["limits_fs"] and fresh["macro"] <= 0
                and all(fresh[k] <= 250000 <= latest[k] for k in latest), "Unverified useful skew answer")
        winners[name] = {label: [dict(leaf_a=names[e.src], leaf_b=names[e.dst], edge=list(e),
                                     raw=evidence[e][0], witness=list(evidence[e][1])) for e in path]
                         for label, path in paths[name].items()}
    for filename, body in files.items():
        if create:
            with (out / filename).open("x") as f:
                f.write(body)
        require(body == (out / filename).read_text(), "Different clock evidence")
    require(solver == digest(SOLVER), "Changed clock solver")
    report = dict(schema="pinwheel.timing-skew.v1", replay=REPLAY, attempt="guard-03", gds=gds,
                  graph=digest(tb.SOLVER), solver=solver, profiles=slots.SHA, latest_fs=latest,
                  schemes=schemes, witnesses=winners, history=history,
                  artifacts={k: digest(out / k) for k in files}, qualified_timing=False, physical_change=False)
    if create:
        write(out / "report.json", report)
    require(read_json(out / "report.json") == report, "Different useful skew result")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--benchmark", choices=BENCHMARKS)
    target.add_argument("--tag", help="Replay the guard-03 clock experiment with local graph files")
    parser.add_argument("--recheck", action="store_true")
    parser.add_argument("--fast", action="store_true", help="Skip kernel proofs for portable comparisons")
    args = parser.parse_args()
    if args.benchmark:
        require(not args.recheck, "Use --recheck with a local experiment tag")
        benchmark(args.benchmark, args.fast)
    else:
        require(not args.fast, "The physical graph replay requires the kernel check")
        experiment(tb.directory(args.tag) if args.recheck else tc.fresh(args.tag), not args.recheck)
    print("Ideal leaf phases on fixed graphs. Physical clock and data delays after routing are unknown.")


if __name__ == "__main__":
    main()
