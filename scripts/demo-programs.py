"""Replay one editable Pinwheel experiment, or all three acts with no arguments.

Uses the existing Python host and a local copy of Icarus Verilog. No board,
netlist, proof assistant, web server or network connection is required.
"""
import argparse
from pathlib import Path
import shutil
import time

from streaming_8x4_jane_street_behavior import DEPTH, bridge_source, compile_model, succession
from streaming_8x4_tt_rehearsal import digest, require
from streaming_ready_hx711 import NEXT_CONVERSION, try_program
from collective import echo, parallel, showcase
from collective.toolchain import fresh, git, inputs, save, tool


SUCCESSION = "a4cacb076ff79221228d60c5ccda0a867a902944a64121c33a3a1c036ecd151c"


def masks(bits, widths):
    if any(len(x) != w or set(x)-{"0", "1"} for x, w in zip(bits, widths, strict=True)):
        raise ValueError("Use binary masks of widths " + ", ".join(map(str, widths)))
    return tuple(int(x, 2) for x in bits)


def options():
    p = argparse.ArgumentParser(description=__doc__)
    opt = p.add_mutually_exclusive_group()
    opt.add_argument("--speak", action="store_true", help="four successive images on one chip")
    opt.add_argument("--sensor", choices=NEXT_CONVERSION, help="select the next conversion")
    opt.add_argument("--repair", nargs=3, metavar=("LEFT", "RIGHT", "ACCEPT"),
                     help="two 6-bit requests and one 4-bit mask, e.g. 110001 111110 0010")
    opt.add_argument("--vote", help="7-bit proposals, device 1 on the right, e.g. 0000111")
    p.add_argument("--book", metavar="ROWS", help="7 octal crew masks, job 0 first, e.g. 3067420")
    p.add_argument("--public", action="store_true", help="specialize --repair when the whole table is known")
    p.add_argument("--low", type=int, help="sensor gap (1–256) or ballot LOW clocks (1–12)")
    p.add_argument("--style", choices=("simple", "resident", "shortened"), help="ballot program")
    p.add_argument("--fault", type=int, help="faulty voter 1–7, 0 for none")
    p.add_argument("--wave", help="0 release or 1 sink, longer strings start at acceptance")
    p.add_argument("--lag", type=int, help="honest tap delay in clocks")
    p.add_argument("--late", type=int, help="delay the faulty tap to this honest voter one clock")
    p.add_argument("--listen", action="store_true", help="attach passive listener 8 at the second test")
    p.add_argument("--tag", help="fresh directory name under build/collective (default unique)")
    a = p.parse_args()
    vote_options = (a.style, a.fault, a.wave, a.lag, a.late)
    if a.vote is None and (a.listen or any(x is not None for x in vote_options)):
        p.error("Use ballot options with --vote")
    if not a.repair and (a.book is not None or a.public):
        p.error("Use --book or --public with --repair")
    if a.book is not None and (len(a.book) != 7 or set(a.book)-set("01234567")):
        p.error("Use one octal digit per job, followed by the all-covered row")
    a.book = showcase.Directory(3, tuple(map(int, a.book))) if a.book else showcase.BOOK
    if a.low is not None and a.vote is None and a.sensor is None:
        p.error("Use --low with --sensor or --vote")
    if a.sensor and a.low is not None and not 1 <= a.low <= 256:
        p.error("Choose 1–256 low clocks")
    a.all = not (a.speak or a.sensor or a.repair or a.vote is not None)
    try:
        if a.repair:
            a.repair = masks(a.repair, (6, 6, 4))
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


def speak(out, tools, sequence=True, sensor=None):
    compiler, vvp, files = tools
    bridge = out / "bridge.sv"
    bridge.write_text(bridge_source(DEPTH))
    exe, log = compile_model(compiler, out, "rtl", [*files, bridge])
    save(out / "build.json", log)
    reports = {}
    if sequence:
        evidence = succession(vvp, exe, out / "speak.bin")
        require(evidence["trace"]["sha256"] == SUCCESSION and evidence["trace"]["edges"] == 22323
                and evidence["exit_code"] == 0, "The succession trace changed")
        reports["speak"] = evidence
        print("I    One chip, one cold reset", flush=True)
        for c in evidence["cases"]:
            print(f"     {c['generation']}  {c['case']:9s}   {len(c['image']):2d} words   ends at {c['end_edge']:5d}")
    if sensor:
        pair = try_program(vvp, exe, *sensor)
        reports["sensor"] = pair
        print("I    Two reads per program with a digital HX711 peer")
        for r in pair.values():
            print(f"     {r['next_conversion']:4s}   low {r['low_cycles'][0]:3d}   {r['pulses']} rises"
                  f"   data {r['sample']}   next label {r['following']['sample']:+d}")
    return reports


def simulate(out, tools, name, runs):
    compiler, vvp, files = tools
    machine, log = parallel.compile_network(compiler, vvp, files, out / name, runs[0].job.wires)
    save(out / name / "build.json", log)
    return machine.run(out / name / "replay", runs)


def cooperate(out, tools, masks, book, public):
    runs = [parallel.Run(showcase.repair(*m, book, public=public)) for m in masks]
    budget = runs[0].job.budget()
    print(f"II   {budget['devices']} chips in one simulator, {budget['nets']} signal nets", flush=True)
    lean = ["import Pinwheel.Collective.FlowReturnSpecialize", "open Pinwheel.Collective.Flow.Return.Edit", ""]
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
    (out / "Check.lean").write_text("\n".join(lean), encoding="utf-8")
    if len(rows) == 2:
        edit, = rows[1]["changes"]
        require(not rows[0]["changes"] and edit["port"] == 2 and edit["at"] == 607 and
                edit["payload_xor"] == "2000000000000000", "Lost the single-bit comparison")
    c = rows[0]["cost"]
    print(f"     {c['commands']} commands on a fixed schedule, no intermediate address read")
    print("     Optional Lean calculation written to Check.lean", flush=True)
    return rows


def survive(out, tools, trials):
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


def main():
    a = options()
    start = time.monotonic()
    out = fresh(a.tag if a.tag is not None else f"demo-{time.time_ns()}")
    print(f"Local RTL replay in {out}", flush=True)
    files = inputs(None, None)["rtl"]
    compiler, vvp = tool("iverilog"), tool("vvp")
    tools = compiler, vvp, files
    git_info = None
    if shutil.which("git") and (Path(__file__).resolve().parents[1] / ".git").exists():
        git_info = dict(head=git("rev-parse", "HEAD"), changes=git("status", "--short"))
    info = dict(git=git_info, board_exercised=False, files={str(f): h for f, h in files.items()},
                tools={str(x): digest(x) for x in (compiler, vvp)})
    save(out / "inputs.json", info)
    reports = {}
    if a.speak or a.sensor or a.all:
        sensor = ("B32", 4) if a.all else ((a.sensor, a.low or 4) if a.sensor else None)
        reports.update(speak(out, tools, a.speak or a.all, sensor))
    if a.repair or a.all:
        reports["repair"] = cooperate(out, tools, tuple(showcase.REPAIRS) if a.all else [a.repair], a.book, a.public)
    if a.vote or a.all:
        reports["vote"] = survive(out, tools, showcase.ballots() if a.all else [(a.vote, None)])
    require(files == inputs(None, None)["rtl"] and
            all(digest(Path(path)) == value for path, value in info["tools"].items()), "Inputs changed")
    elapsed = round(time.monotonic()-start, 3)
    save(out / "passed.json", dict(seconds=elapsed, provenance=info, **reports))
    print(f"PASS  Checked public pins and receipts, including any reported split ({elapsed:.1f}s).")


if __name__ == "__main__":
    main()
