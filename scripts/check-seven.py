"""Check all canonical seven-chip ballots and measure exact trace reuse.

Run all 1,024 networks on RTL. If supplied, run guard-03 on eight
representatives. For every chip of every case check the full local
history against a representative. A per-chip match does not count
as another execution of the gate network. Two extra RTL controls short
the wires, outside the agreement theorem. Use --echo for the
resident echo, --roles to price forwarding, --relay for two consecutive
votes or --aperture for the staggered single pulse. Use --restart
for the one-chip control on repeated STARTs. Use --board for two
reprogramming steps and a wiring control.
"""
import argparse
from collections import Counter
from dataclasses import asdict
from hashlib import sha256
from itertools import islice
from pathlib import Path
import time

from collective import echo, parallel
from collective.seven import Election, trials
from collective.seven_pins import inspect, install
from collective.slots import nets
from collective.toolchain import fresh, save, setup, unchanged
from streaming_8x4_tt_rehearsal import digest, require


# Physical trajectories with no clamp, clamp on A or clamp on B.
# The nonempty banks need a no and a yes image in each representative.
COVER = (Election(0), Election(1), Election(8), Election(9),
         Election(2, 0, "1"), Election(8, 0, "1"),
         Election(16, 3, "1"), Election(1, 3, "1"))


def batch(machine, folder, elections):
    runs = [install(e) for e in elections]
    traces = machine.run(folder, runs)
    rows = [dict(case=asdict(e), **inspect(run, group))
            for e, run, group in zip(elections, runs, traces, strict=True)]
    save(folder / "results.json", rows)
    return traces, rows


def short_control(out, compiler, vvp, rtl, seen):
    """Repeat two canonical ballots, physically shorting the two signal nets."""
    cases = (Election(0, 0, "1"), Election(8, 0, "0"))
    runs = [install(e, cross=True) for e in cases]
    for e, run in zip(cases, runs, strict=True):
        original = install(e)
        require(e in seen and not e.check() and len(nets(original.job.wires)) == 2,
                "Expected a canonical no on the two separate wires")
        require(len(nets(run.job.wires)) == 1 and list(run.stimulus()) == list(original.stimulus()),
                "Change only the connection")
    model, log = parallel.compile_network(compiler, vvp, rtl, out, runs[0].job.wires)
    save(out / "build.json", log)
    groups = model.run(out / "short", runs)
    rows = [dict(case=asdict(r.job.ballot), **inspect(r, g)) for r, g in zip(runs, groups, strict=True)]
    require(all(r["decisions"] == [None]+[True]*6 and r["raw"] == [0]*7 for r in rows),
            "The short must turn both ballots to yes")
    save(out / "short/results.json", rows)
    return dict(cases=len(rows), edges=sum(r["edges"] for r in rows))


def check(out, netlist=None, models=None):
    start, files, compiler, vvp, info = setup(out, netlist, models)
    wires = install(COVER[0]).job.wires

    # These are actual bytes, not hashes, masked records or per-port statistics.
    index = {}
    counts = Counter()
    outcomes = Counter()
    seen = set()
    stream = sha256()
    edges = 0

    def collect(path, machine, cases):
        nonlocal edges
        groups, rows = batch(machine, path, cases)
        for e, chips, row in zip(cases, groups, rows, strict=True):
            require(e not in seen, "Repeated election")
            seen.add(e)
            edges += row["edges"]
            stream.update(bytes.fromhex(row["trace"]))
            outcomes["yes" if e.check() else "no"] += 1
            for i, chip in enumerate(chips):
                record = bytes(chip.records)
                if e in COVER:
                    index.setdefault(record, (COVER.index(e), i))
                require(record in index, f"Uncovered record in {e}, chip {i}")
                counts[index[record]] += 1

    machine, log = parallel.compile_network(compiler, vvp, files["rtl"], out / "rtl", wires)
    save(out / "rtl/build.json", log)
    collect(out / "rtl/representatives", machine, COVER)
    rest = (q for q in trials() if q not in COVER)
    while cases := tuple(islice(rest, 32)):
        collect(out / f"rtl/from-{len(seen):04}", machine, cases)
        print(f"RTL: {len(seen)} cases, {len(index)} local records", flush=True)
    require(len(seen) == 1024 and seen == set(trials()) and sum(counts.values()) == 7*len(seen),
            "Missing case or incomplete trace cover")
    require(outcomes == {"yes": 840, "no": 184}, "Unexpected outcomes")
    rows = [dict(representative=r, port=i, trace_sha256=sha256(record).hexdigest(), uses=counts[r, i])
            for record, (r, i) in index.items()]
    report = dict(rtl_cases=len(seen), rtl_edges=edges, outcomes=dict(outcomes),
                  local_records=len(index), ports=sum(counts.values()), cover=rows,
                  rtl_trace_sha256=stream.hexdigest(), gate_cases=0, gate_edges=0)
    save(out / "rtl/cover.json", report)
    report["short_rtl"] = short_control(out / "shorted", compiler, vvp, files["rtl"], seen)
    if netlist:
        print(f"Gates: {len(COVER)} connected representatives", flush=True)
        gates, log = parallel.compile_network(compiler, vvp, files["gates"], out / "gates", wires)
        save(out / "gates/build.json", log)
        groups, rows = batch(gates, out / "gates/representatives", COVER)
        for file in ("network.sv", "representatives/stimulus.hex",
                     "representatives/pins.hex", "representatives/results.json"):
            require((out/"gates"/file).read_bytes() == (out/"rtl"/file).read_bytes(),
                    f"RTL and gate files differ for {file}")
        for record, (r, i) in index.items():
            require(groups[r][i].records == record, "Uncovered local history at gates")
        report.update(gate_cases=len(COVER), gate_edges=sum(r["edges"] for r in rows))

    unchanged(netlist, models, files, info)
    save(out / "passed.json", dict(provenance=info, **report, elapsed_seconds=round(time.monotonic()-start, 3)))
    print("PASS", report["rtl_trace_sha256"], out)


def check_resident(suite, out, netlist=None, models=None, *, roles=False):
    """Compare one common assembly, then vary the propagation in RTL."""
    start, files, compiler, vvp, info = setup(out, netlist, models)

    def replay(name, sources, cases):
        names, jobs, expect = zip(*cases, strict=True)
        print(name, *names, flush=True)
        folder = out / name
        model, log = parallel.compile_network(compiler, vvp, sources, folder, jobs[0].job.wires)
        save(folder / "build.json", log)
        groups = model.run(folder / "batch", jobs)
        results = {}
        for key, job, chips, decisions in zip(names, jobs, groups, expect, strict=True):
            r = suite.inspect(job, chips)
            require([echo.decisions(row) for row in r["rounds"]] == decisions,
                    f"Unexpected local outcomes in {key}")
            results[key] = r
        save(folder / "results.json", results)
        return results

    cases = echo.costs if roles else suite.examples
    shared = replay("rtl", files["rtl"], cases())
    extras = {}
    for case in (() if roles else suite.disturbances()):
        extras.update(replay(case[0], files["rtl"], [case]))
    if netlist:
        gates = replay("gates", files["gates"], cases())
        require(gates == shared, "Different gate results")
        for path in ("network.sv", "batch/stimulus.hex", "batch/pins.hex"):
            require((out/"gates"/path).read_bytes() == (out/"rtl"/path).read_bytes(),
                    f"Different gate history for {path}")
    unchanged(netlist, models, files, info)
    rows = {**shared, **extras}
    report = dict(rtl_edges=sum(v["edges"] for v in rows.values()),
                  gate_edges=sum(v["edges"] for v in shared.values()) if netlist else 0,
                  rtl_rounds=sum(len(v["rounds"]) for v in rows.values()),
                  gate_rounds=sum(len(v["rounds"]) for v in shared.values()) if netlist else 0,
                  rtl_results=digest(out / "rtl/results.json"))
    save(out / "passed.json", dict(provenance=info, **report, elapsed_seconds=round(time.monotonic()-start, 3)))
    print("PASS", report, out)


def check_board(out, netlist, models):
    """Check a wiring control with exactly the same host and fault stimulus.

    One vvp per session, seven connected chips per simulator. Never split
    a run at a reload or reset the board between its transfers.
    """
    from concurrent.futures import ThreadPoolExecutor
    from collective import two_pins, two_wires

    start, files, compiler, vvp, info = setup(out, netlist, models)
    cases = (("shared", two_pins.NORMAL, (8, 9, 63)), ("lost", two_pins.BROKEN, (8,)))
    report = {}
    for kind, sources in files.items():
        folder = out / kind
        folder.mkdir()
        jobs = []
        deadline = time.monotonic()+600
        for name, board, xs in cases:
            root = folder / name
            model, log = parallel.compile_network(compiler, vvp, sources, root, board.wires())
            save(root / "build.json", log)
            for x in xs:
                jobs.append((model, name, board, x))

        def replay(job):
            model, name, board, x = job
            key = name+"/"+str(x)
            run = two_wires.install(x, board=board)
            print(kind, key, flush=True)
            traces, = model.run(folder / key, [run], deadline=deadline)
            result = two_pins.inspect(run, traces, board)
            save(folder / key / "result.json", result)
            if kind == "gates":
                for path in ("stimulus.hex", "pins.hex", "result.json"):
                    require(digest(out / "rtl" / key / path) == digest(folder / key / path),
                            f"Different gate history for {key} {path}")
            return key, result

        with ThreadPoolExecutor(max_workers=4) as pool:
            rows = dict(pool.map(replay, jobs))
        require(digest(folder / "shared/8/stimulus.hex") == digest(folder / "lost/8/stimulus.hex"),
                "Wiring control changed the stimulus")
        if kind == "gates":
            for name, _, _ in cases:
                require(digest(out / "rtl" / name / "network.sv") == digest(folder / name / "network.sv"),
                        "Changed network")
        save(folder / "results.json", rows)
        report[kind] = dict(edges=sum(r["cost"]["edges"] for r in rows.values()),
                            results=digest(folder / "results.json"))
    unchanged(netlist, models, files, info)
    save(out / "passed.json", dict(provenance=info, results=report, elapsed_seconds=round(time.monotonic()-start, 3)))
    print("PASS", report, out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--board", action="store_true", help="one board, multiple installed programs")
    mode.add_argument("--aperture", action="store_true", help="check the single pulse and timing controls")
    mode.add_argument("--restart", action="store_true", help="exercise one-chip feedback across RELEASE")
    mode.add_argument("--relay", action="store_true", help="check five installed handoff designs twice each")
    mode.add_argument("--roles", action="store_true", help="price agreement and forwarding separately")
    mode.add_argument("--echo", action="store_true", help="check the resident ballot and controls instead")
    parser.add_argument("--tag", required=True, help="fresh name under build/collective/")
    parser.add_argument("--netlist", type=Path, help="guard-03 logical netlist")
    parser.add_argument("--models", type=Path, help="both IHP functional models")
    args = parser.parse_args()
    if bool(args.netlist) != bool(args.models):
        parser.error("Provide --netlist and --models together")
    if args.netlist:
        args.netlist, args.models = args.netlist.absolute(), args.models.absolute()
    out = fresh(args.tag)
    if args.board:
        check_board(out, args.netlist, args.models)
    elif args.restart:
        from collective import once
        check_resident(once, out, args.netlist, args.models)
    elif args.relay:
        from collective import relay
        check_resident(relay, out, args.netlist, args.models)
    elif args.echo or args.aperture or args.roles:
        from collective import aperture
        check_resident(aperture if args.aperture else echo, out, args.netlist, args.models,
                       roles=args.roles)
    else:
        check(out, args.netlist, args.models)


if __name__ == "__main__":
    main()
