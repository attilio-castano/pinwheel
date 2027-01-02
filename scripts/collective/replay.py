"""Compare independent session, RTL and optional gate runs of fixed Flow installations."""
import argparse
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
import time

from streaming_8x4_tt_rehearsal import digest, require

from . import bank, demo_checks, parallel
from .toolchain import fresh, save, setup, unchanged


@dataclass(frozen=True)
class Case:
    name: str
    job: object
    kind: str
    inspect: Callable  # (job, traces, *, evidence=None) → checked observations
    claim: Callable    # (job, traces, observations) → Lean text


def check(out, netlist, models, prove, cases, verify, *, extra=None):
    """Compare every edge. Quote RTL pins only after matching the session model."""
    start, files, compiler, vvp, info = setup(out, netlist, models)
    cases = list(cases)
    names = {c.name for c in cases}
    require(cases and len(names) == len(cases), "Empty suite or duplicate case")
    estimate = sum(c.job.budget()["edges"] for c in cases)
    require(0 < estimate < 1_000_000, "Suite outside the replay budget")
    groups, refs = {}, {}
    for case in cases:
        name, job = case.name, case.job
        groups.setdefault(job.wires, []).append(case)
        print("Lean session", name, flush=True)
        traces, replies, report = bank.execute(None, name, job.images, job.wires, job.plans,
                                               job.length, joined=True, periods=job.periods)
        refs[name] = case.inspect(job, traces, evidence=(replies, report))
    summary = bank.summary(refs.values())
    save(out / "sessions.json", refs)
    require(summary["chip_edges"] == estimate, "Sessions differ from the budget")
    verify(refs)
    checks = demo_checks.Checks()
    extra = extra or {}
    require(names.isdisjoint(extra), "Reused proof name")
    for name, text in extra.items():
        checks.add(name, text)
    for kind, sources in files.items():
        root = out / kind
        root.mkdir()
        deadline = time.monotonic()+600

        def run(group):
            j, (wires, entries) = group
            print(kind, j, len(entries), flush=True)
            folder = root / str(j)
            machine, log = parallel.compile_network(compiler, vvp, sources, folder, wires)
            save(folder / "build.json", log)
            data = machine.run(folder / "replay", [parallel.Run(c.job) for c in entries], deadline=deadline)
            rows, claims = {}, {}
            for case, traces in zip(entries, data, strict=True):
                name = case.name
                row = case.inspect(case.job, traces)
                require(row["trace"] == refs[name]["reference_sha256"], f"Pin disagreement on {name}")
                rows[name] = row
                if kind == "rtl":
                    claims[name] = case.kind, case.claim(case.job, traces, row)
            save(folder / "results.json", rows)
            if kind == "gates":
                for file in ("network.sv", "replay/stimulus.hex", "replay/pins.hex", "results.json"):
                    require(digest(folder / file) == digest(out / "rtl" / str(j) / file),
                            f"Different RTL and gate runs for {j} {file}")
            return claims

        with ThreadPoolExecutor(max_workers=4) as pool:
            for claims in pool.map(run, enumerate(groups.items())):
                for name, (scope, body) in claims.items():
                    checks.add(name, body, kind=scope)
        require(time.monotonic() <= deadline, f"{kind} exceeded the replay budget")
    unchanged(netlist, models, files, info)
    receipt = checks.write(out, refs | extra)
    if prove:
        receipt = demo_checks.prove(out, receipt)
    save(out / "lean.json", receipt)
    save(out / "passed.json", dict(summary=summary, provenance=info, backends=list(files),
                                   proofs_checked=receipt["checked"],
                                   elapsed_seconds=round(time.monotonic()-start, 3)))
    print("PASS", summary, out)


def main(doc, run):
    parser = argparse.ArgumentParser(description=doc)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--prove", action="store_true")
    parser.add_argument("--netlist", type=Path)
    parser.add_argument("--models", type=Path)
    args = parser.parse_args()
    if bool(args.netlist) != bool(args.models):
        parser.error("Provide --netlist and --models together")
    if args.netlist:
        args.netlist, args.models = args.netlist.absolute(), args.models.absolute()
    run(fresh(args.tag), args.netlist, args.models, args.prove)
