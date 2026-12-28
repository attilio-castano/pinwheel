"""Check a possible SPI select pulse on the real four-upload succession.

At SPI start, moving a high level onto a newly enabled active-low select
can briefly expose its old low level. Preserve the program words, timing,
and peer stimulus. Change only the prior I²C COMMIT's disabled idle level
and its frame CRC. Compare every settled observation in RTL and gates.
"""
import argparse
from itertools import groupby, pairwise
from pathlib import Path

import streaming_8x4_jane_street_behavior as behavior
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import streaming_transport as protocol
import submission_equivalence as eq
from submission_shift_hold import PDK, TRACE
import timing_budget as tb
import timing_closure as tc

CS = 4
PREPARE = 2282
LEVEL = 9 + behavior.OBSERVATIONS.index("levels")
ENABLE = 9 + behavior.OBSERVATIONS.index("enabled")


# These startpoints are common to the original and derived netlists.
# Query the rising and falling data arcs separately. The worst output
# endpoint alone can be an unrelated combinational path from reset.
SELECT = {
    "rise": ("engine.core._2107_/Q", "uio_out[2]"),
    "fall": ("engine.core._2107_/Q", "uio_out[2]"),
    "enable": ("engine.core._2110_/Q", "uio_oe[2]"),
}
PERIOD = 20_000_000
UNCERTAINTY = 250_000
OUTPUT_MAX = 4_000_000


def probe(original):
    end = '    puts "PINWHEEL_ELECTRICAL_COMPLETE $corner"'
    require(original.count(end) == 1, "Changed STA probe")
    extra = r"""    foreach mode {min max} {
        foreach {event sense src dst} {
            rise rise engine.core._2107_/Q {uio_out[2]}
            fall fall engine.core._2107_/Q {uio_out[2]}
            enable rise engine.core._2110_/Q {uio_oe[2]}
        } {
            set found [find_timing_paths -corner $corner -path_delay $mode -through [get_pins $src] \
                -${sense}_to [get_ports $dst] -unique_paths_to_endpoint -endpoint_path_count 1 -group_path_count 1]
            if {[llength $found] != 1} {error "Missing select event"}
            set rp [lindex $found 0]
            if {[$rp is_unconstrained]} {error "Unconstrained select event"}
            set a [get_full_name [get_property $rp startpoint]]
            set b [get_full_name [get_property $rp endpoint]]
            puts "PINWHEEL_SELECT\t$event\t$mode\t$a\t$b\t[get_property $rp slack]"
        }
    }
"""
    return original.replace(end, extra + end)


def arrivals(text):
    """Infer arrivals in fs on the zero-minimum, 4 ns maximum output profiles."""
    values = {}
    for line in text.splitlines():
        if not line.startswith("PINWHEEL_SELECT"):
            continue
        prefix, event, mode, start, end, slack = line.split("\t")
        key = event, mode
        require(prefix == "PINWHEEL_SELECT" and (start, end) == SELECT.get(event)
                and mode in ("min", "max") and key not in values, "Unexpected SPI select arc")
        values[key] = (tc.fs(slack) + UNCERTAINTY if mode == "min" else
                       PERIOD - UNCERTAINTY - OUTPUT_MAX - tc.fs(slack))
    require(len(values) == 6 and all(0 < values[e, "min"] <= values[e, "max"] for e in SELECT),
            "Missing or reversed SPI select window")
    return {e: [values[e, "min"], values[e, "max"]] for e in SELECT}


def separation(cases, lead_cycles):
    """Bound enable after data-high and data-low after enable at the macro pins.

    The early and late extrema can even be from different load scenarios.
    Charge 5 fs per arrival for reporting tolerances. Only separated edges
    incur the additional between-edge uncertainty.
    """
    require(cases and type(lead_cycles) is int and lead_cycles >= 0, "Invalid preparation window")
    earliest = {e: min(x[e][0] for x in cases.values()) - 5 for e in SELECT}
    latest = {e: max(x[e][1] for x in cases.values()) + 5 for e in SELECT}
    matched = [case["enable"][i] - case["rise"][i] for case in cases.values() for i in (0, 1)]
    return dict(cases=len(cases), matched_min_fs=min(matched), matched_max_fs=max(matched),
                same_edge_min_fs=earliest["enable"] - latest["rise"],
                same_edge_max_fs=latest["enable"] - earliest["rise"],
                prepared_min_fs=lead_cycles * PERIOD - UNCERTAINTY + earliest["enable"] - latest["rise"],
                high_min_fs=PERIOD - UNCERTAINTY + earliest["fall"] - latest["enable"])


def requests(rows):
    frames = []
    for csn, block in groupby(rows, key=lambda row: row[2]):
        group = list(block)
        if csn:
            continue
        require(len(group) in (88, 104), "Unexpected quad phase count")
        if len(group) == 104:
            continue
        packet = 0
        for a, b in zip(group[::2], group[1::2], strict=True):
            require(a[3] == 0 and b[3] == 1 and 0 <= a[4] == b[4] < 16, "Malformed quad request")
            packet = (packet << 4) | a[4]
        item = protocol.decode_request(packet)
        require(item.sequence == len(frames), "Unexpected sequence")
        frames.append((item, group[0][0]))
    return frames


def preload(rows):
    require(len(rows) == 22323 and all(r[0] == i for i, r in enumerate(rows, 1)), "Wrong succession")
    frames = requests(rows)
    commits = [x for x in frames if x[0].opcode == protocol.Opcode.COMMIT]
    require(len(commits) == 4, "Expected four uploads")
    original, edge = commits[1]
    i = original.sequence
    words = behavior.i2c_image().words
    expected = [protocol.command(i - len(words) + n, protocol.Opcode.WRITE, address=n, word=w)
                for n, w in enumerate(words)]
    require(i >= len(words) and [r for r, _ in frames[i - len(words):i]] == expected
            and original == protocol.command(i, protocol.Opcode.COMMIT, count=len(words)),
            "Unexpected I2C program or prior idle settings")
    revised = protocol.command(i, protocol.Opcode.COMMIT, count=len(words), idle_levels=CS, idle_enabled=0)
    result = list(rows)
    for j in range(88):
        index = edge - 1 + j
        value = (revised.packet >> (172 - 4 * (j // 2))) & 15
        row = rows[index]
        result[index] = (*row[:4], value, *row[5:])
    frames[i] = revised, edge
    require(requests(result) == frames, "Changed other host requests")
    return result


def joint(rows):
    return [b[0] for a, b in pairwise(rows) if (a[LEVEL] ^ b[LEVEL]) & (a[ENABLE] ^ b[ENABLE])]


def compare(original, revised):
    """The only permitted output change is an internal level while that driver is off."""
    changed = []
    for a, b in zip(original, revised, strict=True):
        require(a[:4] == b[:4] and a[5:LEVEL] == b[5:LEVEL] and a[LEVEL + 1:] == b[LEVEL + 1:],
                "Changed peer, sampled inputs, output enables or settled wires")
        if a[LEVEL] != b[LEVEL]:
            require((a[LEVEL] ^ b[LEVEL]) == CS and b[LEVEL] & CS and not b[ENABLE] & CS,
                    "Changed driven data")
            changed.append(b[0])
    require(joint(original) == [15288] and not joint(revised), "Unexpected joint level and enable transitions")
    rises = [b[0] for a, b in pairwise(revised) if not a[ENABLE] & CS and b[ENABLE] & CS]
    require(rises == [15288] and changed == [5670, *range(13006, 15288)], "Wrong preparation interval")
    start = rises[0]
    before, drive, select = revised[start-2:start+1]
    require(start - changed[1] == PREPARE and before[LEVEL] & drive[LEVEL] & CS
            and not select[LEVEL] & CS and drive[ENABLE] & select[ENABLE] & CS,
            "First driven select was not idle high for one cycle")
    high = changed[1]
    return dict(changed_samples=len(changed), high_at=high, enabled_at=start, selected_at=start + 1,
                lead_cycles=start - high, idle_cycles=1)


def replay(vvp, executable, rows):
    result = []
    with behavior.QuadRTL(vvp, executable, record_limit=0) as sim:
        for r in rows:
            observed = sim.tick(initialize=r[1], csn=r[2], sck=r[3], mosi=r[4], drive=behavior.PadDrive(*r[5:9]))
            result.append((*r[:9], *(observed[k] for k in behavior.OBSERVATIONS)))
    require(sim.process.returncode == 0, "Incomplete wire replay")
    return result


def run(work, logic, corpus, deps, out):
    file_record(corpus, "exact-succession.bin", TRACE)
    original = list(behavior.EDGE.iter_unpack((corpus / "exact-succession.bin").read_bytes()))
    modified = preload(original)
    inputs = read_json(logic / "report.json")
    require(inputs["attempt"] == work.name and inputs["equivalent"] and inputs["replay"]["public_trace"] == TRACE,
            "Match a verified public replay")
    net = work / "route/implemented.v"
    file_record(net.parent, net.name, inputs["netlist"])
    suite = deps / "tools/oss-cad-suite"
    require(eq.tools(suite) == inputs["tools"], "Changed simulator")
    vendor = deps / "pdk" / PDK / "libs.ref/sg13cmos5l_stdcell/verilog"
    for folder, hashes in ((vendor, behavior.PDK_MODELS), (tc.ROOT / "src", behavior.RTL)):
        for file, sha in hashes.items():
            file_record(folder, file, sha)
    bridge = out / "bridge.sv"
    bridge.write_text(behavior.bridge_source(behavior.DEPTH))
    traces = {}
    for name, files in (("rtl", [tc.ROOT / "src" / k for k in behavior.RTL]),
                        ("gate", [*(vendor / k for k in behavior.PDK_MODELS), net])):
        exe, _ = behavior.compile_model(suite / "bin/iverilog", out, name, [*files, bridge])
        rows = replay(suite / "bin/vvp", exe, modified)
        path = out / (name + ".bin")
        path.write_bytes(b"".join(behavior.EDGE.pack(*r) for r in rows))
        traces[name] = dict(summary=compare(original, rows), sha256=digest(path))
    require(traces["rtl"] == traces["gate"] and eq.tools(suite) == inputs["tools"]
            and digest(net) == inputs["netlist"], "RTL and gate samples differ or inputs changed")
    report = dict(schema="pinwheel.select-replay.v1", logic=digest(logic / "report.json"),
                  original=TRACE, attempt=work.name, result=traces["gate"], qualified_timing=False)
    write(out / "report.json", report)
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("attempt", "logic", "tag"):
        parser.add_argument("--" + name, required=True)
    for name in ("corpus", "deps"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    run(tb.directory(args.attempt), tb.directory(args.logic), args.corpus.resolve(strict=True),
        args.deps.resolve(strict=True), tc.fresh(args.tag))
