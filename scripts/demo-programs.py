"""Replay one editable Pinwheel experiment, or all three acts with no arguments.

Uses the existing Python host and a local copy of Icarus Verilog. No board,
netlist, proof assistant, web server or network connection is required.
"""
import argparse
from dataclasses import asdict
import time

from streaming_8x4_jane_street_behavior import succession
from streaming_8x4_tt_rehearsal import require
from streaming_ready_hx711 import NEXT_CONVERSION, try_program
from collective import (bank, demo_board, demo_clock, demo_fold, demo_vote, dial, dial_trials, echo,
                        flow_layout, parallel, protocols, quiet, quiet_images, quiet_pins, quiet_trials,
                        relay, script_pins, showcase, source_check)
from collective.demo_checks import Checks, personalities, prove, sensor_images
from collective.bench import compile_chip, simulate
from collective.toolchain import fresh, save, setup, unchanged


SUCCESSION = "a4cacb076ff79221228d60c5ccda0a867a902944a64121c33a3a1c036ecd151c"


DIAL_SUITE = "1ed2848011c43d88a2e64b2f4b0be9cbf20d89aadba1c6c118f2b5d2059fe945"
ADVANCES = {str(dial.DEFAULT.edit("B", 2, rule).timing(8)): name for name, rule in dial_trials.NAMES.items()}


def masks(bits, widths):
    if any(len(x) != w or set(x)-{"0", "1"} for x, w in zip(bits, widths, strict=True)):
        raise ValueError("Use binary masks of widths " + ", ".join(map(str, widths)))
    return tuple(int(x, 2) for x in bits)


def options():
    p = argparse.ArgumentParser(description=__doc__)
    opt = p.add_mutually_exclusive_group()
    opt.add_argument("--speak", action="store_true", help="four successive images on one chip")
    opt.add_argument("--sensor", choices=NEXT_CONVERSION, help="select the next conversion")
    opt.add_argument("--clock", nargs="?", const="tour", choices=("tour", *NEXT_CONVERSION),
                     help="listen on PD_SCK alone, optionally choose the sender setting")
    p.add_argument("--reader", metavar="PLAN", help="three (default), early, four, wait, full, "
                   "fast/D for delay allowance D, or FIRST/PERIOD/COUNT[/wait|/full]")
    p.add_argument("--value", type=int, help="signed 24-bit reading (default -123456)")
    p.add_argument("--extra", type=int, help="extend the gap before rise 25 by 0–64 clocks")
    p.add_argument("--ready", type=int, help="assert DOUT ready at tick 256–840 (default 600)")
    opt.add_argument("--board", metavar="BITS",
                     help="lookup, repair and four ballots on seven powered chips, e.g. 001000")
    opt.add_argument("--fold", nargs="?", const="tour", metavar="BITS",
                     help="six local bits on one wire, e.g. 010010, or omit BITS for edits and timing repair")
    p.add_argument("--truth", metavar="RULE", help="for --fold BITS, greater, equal, parity, carry, majority,"
                   " or 16 hexadecimal digits with answer 0 on the right")
    p.add_argument("--pitch", choices=("27", "28", "29", "auto"),
                   help="clocks per answer pair (default 28) or choose for every input and marker 0–3")
    p.add_argument("--marker", type=int, help="override just the marker tap at the reader (0–3) with --fold BITS")
    opt.add_argument("--repair", nargs=3, metavar=("LEFT", "RIGHT", "ACCEPT"),
                     help="two 6-bit requests and one 4-bit mask, e.g. 110001 111110 0010")
    opt.add_argument("--relay", nargs=2, metavar=("PULSE", "IDLE"),
                     help="test two disjoint 7-bit masks for agreement and handoff, e.g. 0011011 0000000")
    opt.add_argument("--vote", help="7-bit proposals, device 1 on the right, e.g. 0000111")
    opt.add_argument("--identify", nargs="?", const="all", choices=("all", *ADVANCES),
                     help="read B2's rule in three trials, optionally choose its advance in clocks")
    opt.add_argument("--quiet-grid", action="store_true", help="12 autonomous replays including four bad timings")
    p.add_argument("--book", metavar="ROWS", help="7 octal crew masks, job 0 first, e.g. 3067420")
    layout = p.add_mutually_exclusive_group()
    layout.add_argument("--quiet", action="store_true", help="compile --repair for simultaneous launch")
    p.add_argument("--late-blocker", action="store_true", help="delay B1 → B2 by an extra tick for --quiet or one --identify case")
    layout.add_argument("--public", action="store_true", help="specialize --repair when the whole table is known")
    p.add_argument("--low", type=int, help="sensor gap (1–256) or ballot LOW clocks (1–12)")
    p.add_argument("--style", choices=("simple", "resident", "shortened"), help="ballot program")
    p.add_argument("--fault", type=int, help="faulty voter 1–7, 0 for none")
    p.add_argument("--wave", help="0 release or 1 sink, longer strings start at acceptance")
    p.add_argument("--lag", type=int, help="tap delay in clocks for --clock, --vote or --fold (0–2, default 2)")
    p.add_argument("--late", type=int, help="delay the faulty tap to this honest voter one clock")
    p.add_argument("--listen", action="store_true", help="attach passive listener 8 at the second test")
    p.add_argument("--prove", action="store_true", help="also build the selected Lean modules and check this edit")
    p.add_argument("--tag", help="fresh directory name under build/collective (default unique)")
    a = p.parse_args()
    vote_options = (a.style, a.fault, a.wave, a.late)
    clock_options = (a.reader, a.value, a.extra, a.ready)
    custom = a.fold is not None and a.fold != "tour"
    if not custom and any(v is not None for v in (a.marker, a.truth, a.pitch)):
        p.error("Choose --fold BITS with --truth, --pitch or --marker")
    if a.lag is not None and a.vote is None and a.clock not in NEXT_CONVERSION and not custom:
        p.error("Choose a single --fold, --clock or --vote case with --lag")
    if a.clock not in NEXT_CONVERSION and any(x is not None for x in clock_options):
        p.error("Choose --clock A128, B32 or A64 with the clock options")
    if a.vote is None and (a.listen or any(x is not None for x in vote_options)):
        p.error("Use ballot options with --vote")
    if not a.repair and (a.book is not None or a.public or a.quiet):
        p.error("Use --book, --quiet or --public with --repair")
    if a.late_blocker and not (a.quiet or a.identify in ADVANCES):
        p.error("Use --late-blocker with --quiet and --repair, or with a single --identify advance")
    if a.book is not None and (len(a.book) != 7 or set(a.book)-set("01234567")):
        p.error("Use one octal digit per job, followed by the all-covered row")
    a.book = showcase.Directory(3, tuple(map(int, a.book))) if a.book else showcase.BOOK
    if a.low is not None and a.vote is None and a.sensor is None:
        p.error("Use --low with --sensor or --vote")
    if a.sensor and a.low is not None and not 1 <= a.low <= 256:
        p.error("Choose 1–256 low clocks")
    a.all = not (a.speak or a.sensor or a.clock or a.board is not None or a.fold is not None or a.repair or a.quiet_grid
                 or a.identify or a.relay or a.vote is not None)
    try:
        if a.clock in NEXT_CONVERSION:
            reader = "three" if a.reader is None else a.reader
            reading = -123456 if a.value is None else a.value
            ready = 600 if a.ready is None else a.ready
            trial = demo_clock.Trial(a.clock, reading, demo_clock.parse_reader(reader), a.extra or 0, a.lag or 0, ready)
            a.clock = [(reader, trial)]
        if a.board is not None:
            a.board, = masks([a.board], [6])
        if custom:
            x, = masks([a.fold], [6])
            lag = 2 if a.lag is None else a.lag
            table = demo_fold.parse("greater" if a.truth is None else a.truth, a.pitch or "28")
            a.fold = [demo_fold.Trial(x, table, lag, lag if a.marker is None else a.marker)]
        elif a.all or a.fold == "tour":
            a.fold = demo_fold.tour()
        if a.repair:
            a.repair = masks(a.repair, (6, 6, 4))
        if a.relay:
            a.relay = echo.Roles(*masks(a.relay, (7, 7)))
        if a.vote is not None:
            mask, = masks([a.vote], [7])
            fault = a.fault or 0
            if not 0 <= fault <= 7 or (a.wave is not None and not fault):
                raise ValueError("Choose --fault 1–7 with --wave")
            a.vote = showcase.Ballot(mask, fault, "0" if a.wave is None else a.wave,
                                     2 if a.low is None else a.low, a.style or "resident",
                                     a.lag or 0, a.late or 0, a.listen)
            a.vote.install()
    except (ValueError, RuntimeError) as exc:
        p.error(str(exc))
    return a


def speak(out, tools, checks, sequence, sensor, clock):
    _, vvp, _ = tools
    exe = compile_chip(out, tools)
    reports = {}
    if sequence:
        evidence = succession(vvp, exe, out / "speak.bin")
        require(evidence["trace"]["sha256"] == SUCCESSION and evidence["trace"]["edges"] == 22323
                and evidence["exit_code"] == 0, "The succession trace changed")
        reports["speak"] = evidence
        checks.add("speak", personalities(evidence["cases"]))
        scripts = (protocols.uart(), protocols.i2c(), protocols.spi(), protocols.jtag())
        calendar = script_pins.series((out / "speak.bin").read_bytes(), scripts)
        save(out / "speak-calendar.json", [asdict(r) for r in calendar])
        checks.add("speak", source_check.uploads(scripts, (c["image"] for c in evidence["cases"])))
        print("I    One chip, one cold reset", flush=True)
        for c, run in zip(evidence["cases"], calendar, strict=True):
            wait = sum(t for _, t in run.stalls)
            print(f"     {c['generation']}  {c['case']:9s}   {len(c['image']):2d} words   ends at {c['end_edge']:5d}"
                  f"   queue wait {wait:3d}   retained at +{run.retained}")
    if sensor:
        pair = try_program(vvp, exe, *sensor)
        reports["sensor"] = pair
        checks.add("sensor", sensor_images(pair))
        for name, first in (("baseline", protocols.hx711()),
                            ("trial", protocols.hx711(sensor[0], low=sensor[1]))):
            row = pair[name]
            checks.add("sensor", source_check.uploads((first, protocols.hx711()),
                       (row["words"], row["following"]["words"])))
        print("I    Two reads per program with a digital HX711 peer")
        for r in pair.values():
            print(f"     {r['next_conversion']:4s}   low {r['low_cycles'][0]:3d}   {r['pulses']} rises"
                  f"   data {r['sample']}   next label {r['following']['sample']:+d}")
    if clock:
        trials = demo_clock.tour() if clock == "tour" else clock
        reports["clock"], proof = demo_clock.watch(out, vvp, exe, trials)
        checks.add("clock", proof)
    return reports


QUIET_SUITE = "7be1f20ab630def9379793ab45a528c7ae4cf813fa3ec04fb39bb6da6a9b6c1d"


def quiet_cases(a):
    if a.repair:
        yield "custom", a.repair, a.book, quiet.late_blocker if a.late_blocker else 2
    else:
        for case in quiet_trials.cases():
            if a.quiet_grid or case[0] in ("before", "after", "late-blocker"):
                yield case


def single_edit(left, right):
    require(left.images == right.images and left.wires == right.wires and
            left.periods == right.periods and left.budget() == right.budget(), "New installation")
    changes = []
    for i, (u, v) in enumerate(zip(left.plans, right.plans, strict=True)):
        for (t, a, n), (y, b, k) in zip(u.frames, v.frames, strict=True):
            require((t, n) == (y, k), "Changed schedule")
            if a != b:
                changes.append((i, t, a.logical ^ b.logical))
    require(changes == [(2, 0, 1 << 96)], "Expected one changed START bit")


def autonomous(out, tools, options, claims):
    plans, groups, rows = {}, {}, []
    for label, m, book, lag in quiet_cases(options):
        net = flow_layout.install(*flow_layout.source(*m, book), lag=lag)
        plans[label] = net
        groups.setdefault(net.wires, []).append((label, m, book, parallel.Run(net)))
    c = next(iter(plans.values())).budget()
    print(f"II   {c['devices']} chips on {c['nets']} nets, {c['words']} words, 22 simultaneous STARTs",
          flush=True)
    if "after" in plans:
        single_edit(plans["before"], plans["after"])
        print("     Before → after changes only A2’s START count, 0 → 1, and the frame CRC.")
    checks = ["import Pinwheel.Collective.FlowQuietSlip\n"]
    for index, group in enumerate(groups.values()):
        directory = f"quiet-{index}"
        traces = simulate(out, tools, directory, [r for _, _, _, r in group])
        for (label, m, book, run), tr in zip(group, traces, strict=True):
            row = quiet_pins.inspect(run.job, tr, *m, book)
            if label != "custom":
                quiet_trials.check(label, row)
            row.update(name=label, directory=directory, masks=m, table=book.eligible,
                       wires=bank.wires(run.job))
            rows.append(row)
            checks.append(quiet_images.claim(len(rows), run.job, row))
            job, crew = row["observed"]
            print(f"     {label:13s} A {m[0]:06b}   B {m[1]:06b}   q {m[2]:04b}"
                  f"   job {job} @ {row['vacancy']}   crew {crew}   RX {row['answer']} @ {row['sample']}")
            if not row["certified"]:
                j, k = row["choices"]
                timed = f"   predicted timeout at port {row['faults'][0]}" if row["faults"] else ""
                print(f"       Outside 0–2 clocks. Intended job {j}, crew {k}, RX {row['expected']}.{timed}")
    if options.quiet_grid:
        history = bank.summary([dict(name="quiet-"+r["name"], edges=r["cost"]["edges"],
                                         reference_sha256=r["trace"]) for r in rows])
        require(history["trace_sha256"] == QUIET_SUITE, "Different pin records")
        print(f"     {history['chip_edges']:,} chip edges   {QUIET_SUITE}")
    claims.add("quiet", "".join(checks))
    print(f"     {c['commands']} commands including boot. No TX or host decisions. Read after tick 580.")
    print(f"     {c['service']:,} active port clocks. {c['wall']:,} clocks through release from cold.")
    print("     Timing faults are marked separately.", flush=True)
    return rows


def identify(out, tools, options, claims):
    groups = dial_trials.groups()
    if options.identify != "all":
        name = ADVANCES[options.identify]
        groups = [("late", quiet.late_blocker, [name])] if options.late_blocker else [("steady", 2, [name])]
    checks = ["import Pinwheel.Collective.FlowQuietSlip\n"]
    rows, reports = [], []
    free = None
    print("II   Find one rule in 22 programs. Three transfers, one installation.", flush=True)
    for group, lag, names in groups:
        runs = [dial_trials.make(name, lag) for name in names]
        results = simulate(out, tools, group, runs)
        for name, run, traces in zip(names, runs, results, strict=True):
            row = dial_trials.inspect(run, traces, name)
            if options.identify == "all":
                if name == "free":
                    free = traces
                if group == "late":
                    row["differences"] = dial_trials.compare_free(free, traces)
            advance = dial.DEFAULT.edit("B", 2, dial_trials.NAMES[name]).timing(8)
            row.update(directory=group, advance=advance)
            rows.append(row)
            checks.append(quiet_images.series(len(rows), run.job, row))
            print(f"     {group:6s} {name:8s}   test {328-advance}   RX {row['bits']}"
                  f" → {row['identified']:8s}" + ("   rule erased" if name != row["identified"] else ""))
            if options.identify != "all":
                for (a, b), r in zip(dial_trials.PROBES, row["rounds"], strict=True):
                    j, k = r["observed"]
                    print(f"       A {a:06b}   B {b:06b}   job {j}   crew {k}"
                          f"   RX {r['answer']} @ {r['sample']}")
            reports.append(dict(name=dial_trials.label(group, name), edges=row["cost"]["edges"],
                                reference_sha256=row["trace"]))
    history = bank.summary(reports)
    if options.identify == "all":
        require(history["trace_sha256"] == DIAL_SUITE, "Different three-round histories")
        print("     Each erased rule matches every output of free. B2’s raw input differs at six ticks.")
    print(f"     {history['chip_edges']:,} chip edges   {history['trace_sha256']}")
    c = rows[0]["cost"]
    print(f"     Each series uses {c['commands']} commands and {c['service']:,} active port clocks."
          f" {c['wall']:,} clocks from cold through release.")
    claims.add("identify", "".join(checks))
    print("     Check.lean covers each installed transfer separately. RTL also checks reuse.")
    return rows


def cooperate(out, tools, masks, book, public, claims):
    layout = "public" if public else "flow"
    runs = [parallel.Run(flow_layout.install(*flow_layout.source(*m, book), layout)) for m in masks]
    budget = runs[0].job.budget()
    print(f"II   {budget['devices']} chips in one simulator, {budget['nets']} signal nets", flush=True)
    lean = ["import Pinwheel.Collective.FlowReturnProblem", "open Pinwheel.Collective.Flow.Return.Edit", ""]
    traces = simulate(out, tools, "repair", runs)
    rows = []
    for m, q, tr in zip(masks, runs, traces, strict=True):
        r = showcase.check_repair(m, q.job, tr, book, public=public)
        job, crew = r["choices"][0], r["crew"]
        t = r["matches"][0]
        stage = f"public test {book.specialize(m[2]):07b}" if public else f"crew {crew} @ {r['matches'][1]}"
        print(f"     {m[0]:06b} {m[1]:06b} {m[2]:04b}   job {job} @ {t}   {stage}"
              f"   RX {r['answer']} @ {r['sample']}")
        lean.extend([f"example : outcome {m[0]} {m[1]} {m[2]} {list(book.eligible)} =",
                     f"    ({job}, {crew}, {'true' if r['answer'] else 'false'}) := by",
                     "  decide +kernel", ""])
        rows.append(r)
    claims.add("repair", "\n".join(lean))
    c = rows[0]["cost"]
    print(f"     {c['commands']} commands on a fixed schedule, no intermediate address read")
    return rows


def survive(out, tools, trials, claims):
    print("III  Seven voters, two banks, host idle from acceptance through decision", flush=True)
    groups = {}
    for trial, expected in trials:
        run = trial.install()
        groups.setdefault(run.job.wires, []).append((trial, run, expected))
    rows = []
    for j, cases in enumerate(groups.values()):
        traces = simulate(out, tools, f"vote-{j}", [r for _, r, _ in cases])
        for (trial, run, expected), tr in zip(cases, traces, strict=True):
            row = trial.check(run, tr)
            claims.add("vote", demo_vote.claim(run, tr, row))
            actual = echo.decisions(row)
            require(expected is None or expected == actual, "Different honest outcomes")
            votes = actual[:7]
            kind = "SPLIT" if "0" in votes and "1" in votes else "agree"
            listener = "   listener " + actual[7] if trial.listen else ""
            bound = "covered" if row["certified"] else "no guarantee"
            print(f"     {trial.style:10s} L={trial.low:2d}   {votes}   {kind:5s}   {bound}{listener}")
            if len(cases) == 1:
                print("     Device    Raw A,B on contact edges    Retained at")
                for i, (result, samples, done) in enumerate(zip(actual, row["raw"], row["retained"], strict=True)):
                    if result == "-":
                        continue
                    taps = "  ".join(f"{x & 1},{x >> 1}" for x in samples)
                    print(f"       {i+1}       {taps:<23s}      {done:2d} → {result}")
            rows.append(row)
    print("     1 completed, 0 deliberate timeout, - faulty voter ignored")
    return rows


def forward(out, tools, roles, claims):
    print("III  Send the answer to device 8", flush=True)
    run = relay.install(roles)
    chips, = simulate(out, tools, "relay", [run])
    result = relay.inspect(run, chips)
    print(f"     Voters use {roles.words} words. Listener adds 2. Boot {run.cold} clocks.")
    print(f"     Fault {run.fault+1} holds {'low' if run.job.rounds[0].act(9) else 'released'}. One START count changes.")
    for r in result["rounds"]:
        a, b = r["raw"][7]
        raw = f"{a & 1},{a >> 1} → {b & 1},{b >> 1}"
        record = echo.decisions(r)
        print(f"     {r['proposals']:07b}    A,B  {raw}    voters {record[:7]}    listener {record[7]}")
    print("     1 completed, 0 deliberate timeout, - fault ignored")
    print(f"     Agreement {roles.agrees}. Agreement and handoff {roles.publishes}.")
    if not roles.publishes or roles.words > 18:
        print(f"     Try --relay {relay.repair(roles).pulse:07b} 0000000 for a nearest 18-word solution.")
    claims.add("relay", relay.claim(run, result))
    return result


def main():
    a = options()
    out = fresh(a.tag if a.tag is not None else f"demo-{time.time_ns()}")
    print(f"Local RTL replay in {out}", flush=True)
    start, files, compiler, vvp, info = setup(out)
    tools = compiler, vvp, files["rtl"]
    reports = {}
    claims = Checks()
    if a.speak or a.sensor or a.clock or a.all:
        sensor = ("B32", 4) if a.all else ((a.sensor, a.low or 4) if a.sensor else None)
        reports.update(speak(out, tools, claims, a.speak or a.all, sensor, "tour" if a.all else a.clock))
    if a.board is not None:
        reports["board"] = demo_board.perform(out, tools, a.board, claims)
    if a.fold:
        reports["fold"] = demo_fold.perform(out, tools, a.fold, claims)
    if a.quiet or a.quiet_grid or a.all:
        reports["quiet"] = autonomous(out, tools, a, claims)
    elif a.identify:
        reports["identify"] = identify(out, tools, a, claims)
    elif a.repair:
        reports["repair"] = cooperate(out, tools, [a.repair], a.book, a.public, claims)
    if a.relay:
        reports["relay"] = forward(out, tools, a.relay, claims)
    if a.vote or a.all:
        reports["vote"] = survive(out, tools, showcase.ballots() if a.all else [(a.vote, None)], claims)
    proof = claims.write(out, reports)
    unchanged(None, None, files, info)
    elapsed = round(time.monotonic()-start, 3)
    rtl = dict(seconds=elapsed, provenance=info, **reports)
    if a.prove:
        save(out / "rtl.json", rtl)
        print(f"RTL  Public pins and receipts checked ({elapsed:.1f}s).", flush=True)
        proof = prove(out, proof)
    else:
        print("     Check.lean generated. Add --prove to run it.", flush=True)
    total = round(time.monotonic()-start, 3)
    save(out / "passed.json", dict(rtl, lean=proof, total_seconds=total))
    checks = "Public pins, receipts and selected Lean claims" if a.prove else "Public pins and receipts"
    print(f"PASS  {checks}, including any reported split ({total:.1f}s).")


if __name__ == "__main__":
    main()
