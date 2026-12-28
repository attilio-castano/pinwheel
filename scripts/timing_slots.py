"""Test a launch contract against populated mux locations in the archived control.

These are borrowed input timing profiles, not a placed instance of Pinwheel.
Keep the Pinwheel receiver and timing model fixed. Compare replacing only
the upstream path with borrowing the final AND delay and wire as well.
"""
import argparse
from collections import defaultdict
import hashlib
from pathlib import Path
import re
from zipfile import ZipFile

from streaming_8x4_tt_rehearsal import file_record, require
import timing_closure as tc
import timing_launch as la
import timing_load as tl
import timing_parent as tp
import timing_proof as proof

SELECTED = (1, 17)
PAIRS = (("stress", "split"), ("muxstress", "mux"))
PORTS = tp.ORDER[1:]
SHA = "27fc72258ef5b29a6eb2401656b20fab442b2e9f692bd8db83009f4f0504b1e9"


def placement(text):
    """Read the top-level links independently of the full SDF."""
    slots = defaultdict(set)
    for name, total, body in tl.networks(text):
        if ":um_iw[" not in body:
            continue
        match = re.fullmatch(r"top_I\.branch\[(\d+)\]\.check_mask\.block\[(\d+)\]\.um_I\.(clk|iw\[\d+\])", name)
        require(match and total > 0, "Wrong mux connection")
        b, k = map(int, match.groups()[:2])
        i = 0 if match[3] == "clk" else int(match[3][3:-1])
        pin, = re.findall(r"^\*I \S+:(\S+) I \*D tt_um_\S+$", body, re.M)
        src, = re.findall(r"^\*I \S+:um_iw\[(\d+)\] O \*D tt_mux$", body, re.M)
        require(i < 18 and i not in slots[b, k] and pin == (tp.ORDER + [f"uio_in[{j}]" for j in range(8)])[i]
                and int(src) == 18 * k + i, "Unexpected input packing")
        slots[b, k].add(i)
    require(len(slots) == 51 and SELECTED not in slots and all(len(s) == 18 for s in slots.values()),
            "Wrong populated mux set")
    return set(slots)


def route(j, b, k):
    for n, cell, pin, output in tp.path(j):
        yield (n.replace("branch[1]", f"branch[{b}]").replace("block[17]", f"block[{k}]")
               .replace("genblk2[1]", f"genblk2[{b % 2}]"), cell, pin, output)


def trace(raw, slots):
    text = raw.decode().replace("\\", "")
    wires, cells, outputs = defaultdict(list), defaultdict(list), defaultdict(list)
    for src, dst, t in re.findall(r"\(INTERCONNECT (\S+) (\S+) ([^\n]+)\)\n", text):
        wires[dst].append((src, t))
        if "zbuf_iw_I[" in src and src.endswith(".cell0_I.X"):
            outputs[src].append((dst, t))
    for kind, inst, body in re.findall(r'\(CELLTYPE "([^"]+)"\)\n  \(INSTANCE ([^\n]+)\)\n(.+?)\n \)\n', text, re.S):
        cells[inst].append((kind, body))
    require(len(outputs) == 18 * len(slots), "Changed hierarchy")
    result = {}
    for b, k in sorted(slots | {SELECTED}):
        paths = {}
        for j, signal in enumerate(tp.ORDER):
            prev, terms = f"pad_raw[{tp.PADS[j]}]", []
            for name, kind, pin, output in route(j, b, k):
                (src, wire), = wires[name + "." + pin]
                (master, body), = cells[name]
                require(prev == src and kind == master, "Changed live leg")
                arc, = re.findall(r"\(IOPATH " + pin + " " + output + r" ([^\n]+)\)\n", body)
                terms.extend([tp.pair(wire), tp.pair(arc)])
                prev = name + "." + output
            if (b, k) == SELECTED:
                require(prev not in outputs, "Expected the vacant control slot")
            else:
                (sink, wire), = outputs[prev]
                ff = signal.replace("[", "_").rstrip("]")
                terminal = f"top_I.branch[{b}].check_mask.block[{k}].um_I.block_{b}_{k}.tt_um_I.buf_in_{ff}.A"
                require(sink == terminal and wires[sink] == [(prev, wire)]
                        and wire == "(0.000:0.000:0.000)", "Unexpected final connection")
                terms.append([0] * 6)
            paths[signal] = terms
        result[b, k] = paths
    return result


def bounds(clk, data):
    """Each recorded term allows 0.5 ps rounding. Spread both paths by 5%."""
    n = len(clk)
    require(n in (12, 13) and len(data) == n, "Different path lengths")
    ck, pin = ([sum(values) for values in zip(*path, strict=True)] for path in (clk, data))
    early = 950 * min(pin[0], pin[3]) - 1050 * ck[2] - 1000 * n
    late = 1050 * max(pin[2], pin[5]) - 950 * ck[0] + 1000 * n
    require(-4_000_000 <= early <= late <= 4_000_000, "Unexpected launch skew")
    return early, late


def extract(assets, selector):
    reference = tp.checked(tp.intake(assets, selector))
    rows = []
    with ZipFile(assets / "GDS.zip") as z:
        entry, sha = tl.SPEFS["GDS"]
        data = z.read(entry)
        require(hashlib.sha256(data).hexdigest() == sha, "Different wrapper SPEF")
        slots = placement(data.decode())
        for pvt, sha in tp.SDFS.items():
            raw = z.read(tp.PREFIX.removesuffix("def/") + f"sdf/{pvt}/tt_ihp_wrapper__{pvt}.sdf")
            require(hashlib.sha256(raw).hexdigest() == sha, "Different wrapper SDF")
            paths = trace(raw, slots)
            control = paths[SELECTED]
            require(all(control[p] == reference[pvt][p]["steps_ps"] for p in tp.ORDER), "Different baseline")
            for (b, k), live in paths.items():
                # Only the first 11 terms vary in the upstream experiment.
                upstream = {p: live[p][:11] + control[p][11:] for p in tp.ORDER}
                for pin in PORTS:
                    x = bounds(upstream["clk"], upstream[pin])
                    y = bounds(live["clk"], live[pin])
                    rows.append("\t".join(map(str, (b, k, pvt, pin, *x, *y))))
    return "\n".join(rows) + "\n"


def parse(text):
    slots = defaultdict(dict)
    for line in text.splitlines():
        branch, block, pvt, pin, a, b, x, y = line.split("\t")
        loc = int(branch), int(block)
        values = int(a), int(b), int(x), int(y)
        require((pvt, pin) not in slots[loc] and min(loc) >= 0
                and all(-4_000_000 <= lo <= hi <= 4_000_000 for lo, hi in (values[:2], values[2:]))
                and (loc != SELECTED or values[:2] == values[2:]), "Inconsistent mux trace")
        slots[loc][pvt, pin] = values
    expected = {(pvt, p) for pvt in tc.PVT for p in PORTS}
    require(len(slots) == 52 and SELECTED in slots and sum(b == SELECTED[0] for b, k in slots) == 12
            and all(rows.keys() == expected for rows in slots.values()), "Missing timing channel or location")
    return dict(slots)


def benchmark():
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    file_record(folder, "slots.tsv", SHA)
    return parse((folder / "slots.tsv").read_text())


def envelope(slots, same_row):
    """Include the vacant control and both perturbations for every chosen location."""
    subset = [s for s in slots if not same_row or s[0] == SELECTED[0]]
    result = {}
    for key in slots[SELECTED]:
        entries = [(slots[s][key][i], slots[s][key][i+1], s, name) for s in subset
                   for i, name in ((0, "upstream"), (2, "full"))]
        result[key] = min(entries), max(entries, key=lambda v: v[1])
    return result


def translate(slots, observations, region):
    """Borrow the earliest edge for both polarities and retain the 4 ns maximum."""
    rows, locations = {}, {}
    for case in tc.CORNERS:
        pvt = case.split("-", 1)[1]
        for pin in PORTS:
            key = pvt, pin
            (early, _, low, how), (_, late, high, other) = region[key]
            start, end = slots[SELECTED][key][:2]
            require(early <= start and end <= late, "Original projection escaped")
            for group, split in PAIRS:
                target = group + "-" + case, pin
                hold, latest = observations[target]
                separate, check = observations[split + "-" + case, pin]
                require(latest == check == 4_000_000 - end and hold <= separate + 5,
                        "Different maximum or nonconservative collapsed edges")
                rows[target] = hold + early - start, 4_000_000 - late
                locations[target] = (low, how), (high, other)
    return rows, locations


def program(slots, observations, same_row, lo, hi):
    """Send each hold and each borrowed arrival to Lean before taking any minima."""
    profiles = {}
    for pvt in tc.PVT:
        for pin in PORTS:
            holds = [observations[group + "-" + c, pin][0] for group, _ in PAIRS
                     for c in tc.CORNERS if c.endswith(pvt)]
            profiles[pvt, pin] = slots[SELECTED][pvt, pin][0], holds
    return channel_program(slots, profiles, same_row, lo, hi)


def channel_definitions(slots, profiles, same_row, scale, controls):
    """Supply one reference and a nonempty list of holds in units per fs."""
    require(scale > 0 and profiles.keys() == slots[SELECTED].keys(), "Incomplete launch inputs or units")
    # Even without raw pad controls, 312 chip rows plus the absolute
    # input profiles need this depth for the false-bound diagnostic.
    lines = ["import Pinwheel.Timing.Launch", "open Pinwheel.Timing.Launch Pinwheel.Timing.Closure",
             "set_option maxHeartbeats 8000000", "set_option maxRecDepth 16384",
             "deriving instance DecidableEq for Window"]
    names = {}
    for pvt in tc.PVT:
        for pin in PORTS:
            key = pvt, pin
            base, holds = profiles[key]
            require(holds, "Empty channel")
            spans = []
            for loc in sorted(slots):
                if same_row and loc[0] != SELECTED[0]:
                    continue
                vals = slots[loc][key]
                for i in (0, 2):
                    spans.append(f"⟨{vals[i]*scale}, {vals[i+1]*scale}⟩")
            name = f"channel{len(names)}"
            names[key] = name
            lines.append(f"def {name} : Channel := ⟨{base}, {4000000*scale}, {holds[0]}, {holds[1:]}, "
                         f"{spans[0]}, [{', '.join(spans[1:])}]⟩")
    if controls:
        # Cases with their own launch profile. Their measured hold and
        # remaining late allowance are already relative to the pad. The
        # two checks are independent, so the product of both lists gives
        # the same condition as checking each pair separately.
        holds, late = zip(*controls)
        require(all(0 <= v <= 4000000 * scale for v in late), "Control outside the 4 ns maximum")
        spans = [f"⟨0, {4000000 * scale - v}⟩" for v in late]
        names[None] = "fixedChannels"
        lines.append(f"def fixedChannels : Channel := ⟨0, {4000000*scale}, {holds[0]}, {list(holds[1:])}, "
                     f"{spans[0]}, [{', '.join(spans[1:])}]⟩")
    return lines, names


def group_program(names, lo, hi, suffix=""):
    """Check the exact intersection and its characterization for one group of inputs."""
    first, *rest = names
    return f"""def others{suffix} := [{', '.join(rest)}]
theorem measured{suffix} : shared {first} others{suffix} = ⟨{lo}, {hi}⟩ := by decide +kernel
theorem slotWindow{suffix} (d : Int) (j g : Nat) :
    (∀ c ∈ {first} :: others{suffix}, c.fits d j g) ↔
    ({lo} : Int) + g + j ≤ d ∧ d + j ≤ {hi} := by
  rw [← common, measured{suffix}, Window.accepts_iff]
  dsimp only
  omega

#print axioms slotWindow{suffix}
"""


def channel_program(slots, profiles, same_row, lo, hi, scale=1, controls=()):
    lines, names = channel_definitions(slots, profiles, same_row, scale, controls)
    return "\n".join(lines) + "\n" + group_program(names.values(), lo, hi)


def certify(slots, observations, same_row, result):
    lo, hi = la.range_fs(result, 0, 0)
    source = program(slots, observations, same_row, lo, hi)
    status, log = proof.kernel(source)
    require(status == 0 and log.strip() == "'slotWindow' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "Could not verify the slot interval: " + log[:350])
    bad = program(slots, observations, same_row, lo - 1, hi).split("theorem slotWindow", 1)[0]
    status, error = proof.kernel(bad)
    require(status != 0 and error.count("error:") == 1 and "Tactic `decide` proved" in error and "is false" in error,
            "Bad slot interval accepted or wrong error: " + error[:350])


def input_interval(result, uncertainty=250, guard=25, jitter=100):
    """Nominal launch interval in fs for the given clock and host request in ps."""
    require(min(uncertainty, guard, jitter) >= 0, "Negative host or clock constraint")
    lo, hi = la.range_fs(result, 1000 * jitter, 1000 * guard)
    return lo + (uncertainty - 250) * 1000, hi


def compare(slots, name, same_row, prove=True):
    region = envelope(slots, same_row)
    observations = la.parse(la.benchmark(name))
    rows, sources = translate(slots, observations, region)
    result = la.limits(rows)
    if prove:
        certify(slots, observations, same_row, result)
    lo, hi = input_interval(result)
    witnesses = [(key, *sources[tuple(key)][i]) for i, key in enumerate(result["controlling"])]
    print(f"{name:9} {'same row' if same_row else 'all rows':9} launch [{lo/1000:.3f}, {hi/1000:.3f}] ps, "
          f"25 ps input reserve, ±100 ps. {witnesses}")
    return lo, hi, witnesses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--assets", type=Path, help="Optional archived control for full source replay")
    parser.add_argument("--selector", type=Path)
    parser.add_argument("--benchmark", choices=la.BENCHMARKS, required=True)
    parser.add_argument("--fast", action="store_true", help="Skip the kernel check and negative control")
    args = parser.parse_args()
    require(bool(args.assets) == bool(args.selector), "Supply both parent archive and selector")
    measured = benchmark()
    if args.assets:
        raw = extract(args.assets, args.selector)
        require(hashlib.sha256(raw.encode()).hexdigest() == SHA and parse(raw) == measured, "Changed archived inputs")
    for local in (True, False):
        compare(measured, args.benchmark, local, not args.fast)
