"""Read four guard-03 timing paths for the five-clock Ethernet program.

Use --timing and --budget together to bind the committed rows to local
guard-03 GDS and timing receipts. No CAD flow or design edits are involved.
"""
import argparse
import hashlib
from pathlib import Path
import re

from streaming_8x4_tt_rehearsal import file_record, read_json, require
import timing_budget as tb
import timing_peer as peer
import timing_replay as replay

SOURCE = tb.tc.ROOT / "Pinwheel/Collective/SerialPaths.lean"
PINNED = "b329dae724a77306310bb3aeb150f7f88df6afc7e67e9568f2246bf2d6370b81"
PATHS = (
    ("ui_in[3]", "register", "engine.core._2263_/D", "ui_in[3]"),
    ("ui_in[4]", "register", "engine.core._2264_/D", "ui_in[4]"),
    ("internal", "port", "uio_out[0]", "engine.core._2105_/Q"),
    ("internal", "port", "uio_out[1]", "engine.core._2106_/Q"),
)
KEYS = [(c, e) for c in tb.tc.CORNERS for e in ("0", "1")]


def extract(timing, budget):
    """Verify the replay stamp, GDS, budget and nine exact path partitions."""
    run, _, gds = replay.RUNS["guard"]
    guard = timing / ("replay-pins-" + run)
    file_record(guard, "report.json", replay.PINS)
    record = read_json(guard / "report.json")
    require(record["attempt"] == run and record["gds"] == gds, "Different layout")
    file_record(timing / ("views-" + run), "design.gds", gds)
    require(budget.name == "budget-" + run, "Wrong budget")
    file_record(budget, "report.json", record["inputs"][budget.name])
    require(peer.extract(budget) == peer.benchmark("guard"), "Peer table mismatch")
    rows = {}
    for corner in tb.tc.CORNERS:
        points = {}
        for line in (budget / (corner + ".tsv")).read_text().splitlines():
            group, dest, pin, edge, h, hs, s, ss = line.split("\t")
            key = group, dest, pin, hs
            if key in PATHS:
                ident = edge, PATHS.index(key)
                require(hs == ss and ident not in points, "Wrong or repeated path")
                # Stock 20 ns, 4 ns external. Convert to zero external
                # hold margin and setup cost, retaining graph resolution.
                points[ident] = int(h) - peer.IO, peer.P - peer.IO - int(s)
        require(len(points) == 8, "Incomplete pin coverage")
        for edge in ("0", "1"):
            rows[corner, edge] = sum((points[edge, wire] for wire in range(4)), ())
    return rows


def render(rows):
    return ",\n".join(
        "  -- " + corner + " " + edge + "\n  ⟨" +
        ", ".join(f"⟨{h}, {s}⟩" for h, s in zip(row[::2], row[1::2], strict=True)) + "⟩"
        for (corner, edge), row in rows.items()
    )


def portable():
    source = SOURCE.read_text()
    text = source.split("def paths : List Paths := [\n", 1)[1].split("\n]", 1)[0]
    require(hashlib.sha256(text.encode()).hexdigest() == PINNED, "Altered path rows")
    rows = {}
    lines = text.splitlines()
    for comment, row in zip(lines[::2], lines[1::2], strict=True):
        _, corner, edge = comment.split()
        values = tuple(map(int, re.findall(r"\d+", row)))
        require(len(values) == 8, "Malformed observations")
        rows[corner, edge] = values
    require(list(rows) == KEYS and render(rows) == text, "Wrong order or coverage")
    for line in peer.benchmark("guard").splitlines():
        corner, edge, h, s, clock = line.split("\t")
        x, y, *_, z = rows[corner, edge]
        require((x, y, z) == (int(h), peer.P - peer.IO - int(s), peer.P - peer.IO - int(clock)),
                "The input or TX_EN path differs from the protocol benchmark")
    return rows


def limits(rows):
    for i, label in enumerate(("TX_CLK", "ARM", "TXD", "TX_EN")):
        h = min(r[2*i] for r in rows.values())
        s = max(r[2*i+1] for r in rows.values())
        yield label, h // tb.PS, -(-s // tb.PS)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--timing", type=Path, help="Parent of replay-pins-guard-03 and views-guard-03")
    p.add_argument("--budget", type=Path, help="Path to budget-guard-03")
    options = p.parse_args()
    if bool(options.timing) != bool(options.budget):
        p.error("Supply both directories or neither")
    inputs = portable()
    if options.timing:
        require(extract(options.timing, options.budget) == inputs, "Wrong measurement set")
        print("Rechecked GDS and nine local path partitions.")
    print(f"{len(inputs)} rows. Rounded outwards in ps. No hardware test.")
    for label, h, s in limits(inputs):
        print(f"{label:6} hold credit {h:4} setup cost {s:4}")
