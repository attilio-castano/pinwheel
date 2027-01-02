"""Compare the offline page's small models with public RTL traces.

Pass runs of demo-programs.py or the clock suites. With --sensor-grid
also run all 24 settings in the page, using one new Icarus instance.
With --clock-grid compare every editable reader with the Python model.
With --fold-grid compare all one-wire addresses and delay pairs.
"""
import argparse
from contextlib import contextmanager
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from collective import (demo_clock, demo_fold, dial_trials, echo, fold, fold_pins, parallel, quiet, quiet_images, quiet_pins, quiet_trials,
                        receipts, relay, sensor_clock, showcase)
from collective.seven_pins import ACCEPT
from collective.toolchain import fresh, inputs, save, tool
from streaming_8x4_jane_street_behavior import DEPTH, EDGE, bridge_source, compile_model
from streaming_ready_hx711 import NEXT_CONVERSION, hx711_image, read_sample
from streaming_ready_transport import ReadyHost
from streaming_rtl import QuadRTL
from streaming_transport import QuadTransport
from streaming_wire_cases import EdgeTrace, require


MODEL = Path(__file__).resolve().parents[1] / "docs/programmability/model.js"
NODE = """
const model = require(process.argv[1])
const rows = JSON.parse(require("fs").readFileSync(0, "utf8"))
console.log(JSON.stringify(rows.map(([name, ...args]) => {
  if (name !== "foldGrid") return model[name](...args)
  const {pulses,stops,begin,sample,ticks,selected,answer,expected,pc,phase,word,table,cards,
         pitch,exposed,for_input,for_all} = model.fold(...args)
  return {pulses,stops,begin,sample,ticks,selected,answer,expected,pc,phase,word,table,
          pitch,exposed,for_input,for_all,images:cards.map(c=>c.words)}
})))
"""


def display(*requests):
    child = subprocess.run(["node", "-e", NODE, str(MODEL)], text=True, input=json.dumps(requests),
                           stdout=subprocess.PIPE, check=True, timeout=60)
    return json.loads(child.stdout)


def same(what, a, b):
    require(a == b, f"{what} differs\npage: {a}\npins: {b}")


def columns(window, inputs):
    """Each channel is a full history and the desired bit in it."""
    start = window["start"]
    for row, (values, bit) in zip(window["lines"], inputs, strict=True):
        want = row["values"]
        actual = "".join(str(x >> bit & 1) for x in values[start:start+len(want)])
        same(f"{row['name']} at {start}", want, actual)


def speak(out, report):
    tr = list(EDGE.iter_unpack((out / "speak.bin").read_bytes()))
    pins = [([16,11], [0,0]), ([13,16,16], [0,0,1]),
            ([14,14,16], [3,2,0]), ([14,14,14,16], [3,4,2,0])]
    models = display(*[("record", k) for k in ("uart", "i2c", "spi", "jtag")])
    for m, c, (fields, bits) in zip(models, report["cases"], pins, strict=True):
        same("words", m["words"], [f"{v:016x}" for v in c["image"]])
        same("end", m["end"], c["end_edge"])
        same("RX", m["rx"], c["rx_hex"][:len(m["rx"])])
        # Public edges numbered from 1. Inputs are pre-edge, outputs post-edge.
        signals = [([0]*(1 if k == 16 else 2)+[x[k] for x in tr], b)
                   for k, b in zip(fields, bits, strict=True)]
        columns(m, signals)


def sensor(rows, pins=None):
    models = display(*[("sensor", r["next_conversion"], r["low_cycles"][0]) for r in rows])
    for m, r in zip(models, rows, strict=True):
        same("words", m["words"], [f"{v:016x}" for v in r["words"]])
        same("high clocks", m["highs"], r["high_cycles"])
        same("low clocks", m["gaps"], r["low_cycles"])
        same("rises", len(m["rises"]), r["pulses"])
        same("ready", m["rises"][0], r["ready_to_first"])
        same("next sample", m["following"], r["following"]["sample"])
        if pins is not None:
            trial = pins[r["begin"]:r["end"]]
            first = next(i for i, x in enumerate(trial) if x[13] & x[12] & 1)
            start = first+1-r["ready_to_first"]
            columns(m, [([x[12] for x in trial[start-1:]], 0), ([x[16] for x in trial[start:]], 0)])


def clock_grid():
    delays = (0, 1, 2, 3, 4, 8, 16, 32, 64)
    names = list(sensor_clock.READERS) + [f"fast/{d}" for d in delays]
    names += [f"{a}/{p}/{n}{ref}" for a in range(3, 17) for p in range(a, 17)
              for n in range(1, 7) for ref in ("", "/wait", "/full") if ref != "/full" or p == 10]
    for d in delays:
        cases = display(*[("alternatives", name, d) for name in names])
        for name, actual in zip(names, cases, strict=True):
            reader = demo_clock.parse_reader(name)
            expected = []
            for label in sensor_clock.SHAPES:
                bits = reader.pattern(label, d)
                expected.append(dict(label=label, word=bits, table=reader.decode(bits),
                                     rating=reader.rate(bits, d)))
            same(f"{name} +{d}", actual, expected)
    print(f"PASS  {len(names)} designs × {len(delays)} delays × four input classes")


def clock(out, rows):
    """Compare every displayed tick and every programmed sample of each chip."""
    models = display(*[("clock", dict(setting=r["setting"], value=r["value"], reader=r["program"],
                                      extra=r["extra"], lag=r["lag"], ready=r["ready"])) for r in rows])
    tables = display(*[("alternatives", r["program"], r["extra"]) for r in rows])
    for r, m, table in zip(rows, models, tables, strict=True):
        selected = next(row for row in table if row["label"] == r["expected"])
        same("selected input", selected, dict(label=m["label"], word=m["bits"], table=m["observed"],
                                              rating=m["rating"]))
        sender, tap = sensor_clock.traces(out / r["directory"])
        for chip, log in zip((sender, tap), r["traces"], strict=True):
            same("clock trace", sha256(chip.records).hexdigest(), log["sha256"])
        for key in ("images", "bits", "observed", "times", "highs", "lows", "sender", "listener",
                    "commands", "service"):
            same(key, m[key], r[key])
        same("true label", m["label"], r["expected"])
        actual = sensor_clock.Reader(m["phase"], m["pitch"], m["n"], m["lead"], m["align"])
        same("reader program", actual, sensor_clock.Reader(**r["reader"]))
        if "rating" in r:
            same("decoded word and boundary", m["rating"], r["rating"])
        same("active taps", "".join(str(tap.column(19)[k] & 1) for k in m["times"]), r["bits"])
        for window in m["windows"].values():
            columns(window, [(sender.column(19), 0), (sender.column(15, True), 0),
                             (tap.column(19), 0), (tap.column(14, True), 0)])


def clock_suites(out, receipt):
    """Also accept standalone paired clock suites."""
    names = receipt["provenance"].get("suites", [])
    modes = {"sensor_clock": ("watch", 32), "sensor_wait": ("align", 16),
             "sensor_fast": ("fast", 32)}
    covered = []
    if not names or not set(names) <= modes.keys():
        return covered
    for view, expected in receipt["result_sha256"].items():
        require(view in ("rtl", "gates"), "Unknown clock model")
        folder = out / view
        data = {name: json.loads((folder / (name + ".json")).read_text()) for name in names}
        same("comparison identity", receipts.identity(data), expected)
        for name, cases in data.items():
            prefix, count = modes[name]
            same("number of trials", len(cases), count)
            for j, row in enumerate(cases):
                r = sensor_clock.Reader(**row["reader"])
                if name == "sensor_fast":
                    ref = "/wait" if r.align else "/full" if r.prefix else ""
                    row["program"] = f"{r.first}/{r.stride}/{r.samples}{ref}"
                else:
                    row["program"] = next(k for k, v in sensor_clock.READERS.items() if v == r)
                row["directory"] = f"{prefix}-{j:02d}"
            clock(folder, cases)
            covered.append(f"{name} {view} × {count}")
    return covered


@contextmanager
def reader(out):
    with (out / "stimulus.hex").open("rb") as feed, (out / "pins.hex").open("rb") as pins:
        yield lambda r: r.read(feed, pins)
        require(not feed.read(1) and not pins.read(1), "Extra history")


def repair(out, rows):
    with reader(out / "repair/replay") as read:
        for r in rows:
            a, b, q = r["masks"]
            book = showcase.Directory(3, tuple(r["table"]))
            args = dict(left=a, right=b, accept=q, book="".join(map(str, book.eligible)), direct=r["public"])
            m, = display(("repair", args))
            k = showcase.repair(a, b, q, book, public=r["public"])
            signals = read(parallel.Run(k))
            same("trace", parallel.identity(signals, k.periods), r["trace"])
            for key in ("matches", "sample", "answer", "crew"):
                same(key, m[key], r[key])
            same("schedule", m["granted"], r["grants"])
            same("vacancy", m["job"], r["choices"][0])
            same("mask", m["test"], book.specialize(q))
            w = m["windows"]
            columns(w["grants"], [(signals[i].column(19), 1) for i in (14, 26)])
            for name, block in zip(("job", "crew")[:len(k.blocks)-1], k.blocks[1:], strict=True):
                adapter = signals[block.adapter]
                date = adapter.column(19)
                detector = signals[block.position+block.fast+block.program.sites]
                columns(w[name], [(date, 0), (date, 1), (adapter.column(16, True), 0), (detector.column(19), 1)])
            rx = signals[-2]  # Last chip in the network is the incoming adapter.
            raw = rx.column(19)
            columns(w["result"], [(raw, 1), (raw, 0), (rx.column(14, True), 0)])


def fold_grid(pitch):
    """Check every input × displayed delay pair, each named rule and each possible edit."""
    total = 0
    for name, table in demo_fold.NAMED.items():
        cases = [(lag, marker, 0) for lag in range(3) for marker in range(4)] if name == "greater" else [(0, 2, 0)]
        if name == "greater":
            cases.append((0, 2, 1))
        for lag, marker, swap in cases:
            requests = [("foldGrid", dict(x=x, rule=name, edits=f"{swap<<x:016x}", lag=lag, marker=marker, pitch=pitch))
                        for x in range(64)]
            for x, data in enumerate(display(*requests)):
                altered = fold.Table(table.word ^ (swap << x), pitch)
                plan = fold_pins.forecast(x, (lag, lag, lag, lag, marker, lag), pitch)
                selected = plan["selected"]
                pc = 4+(selected ^ 47)//2
                same(f"{name} {lag} {marker} {x}", data, dict(
                    **plan, answer=altered[selected], expected=altered[x], pc=pc, phase=plan["ticks"] % pitch,
                    pitch=pitch, exposed=altered.exposed(), for_input=altered.fastest([x]).pitch,
                    for_all=altered.fastest().pitch,
                    word=f"{altered.word:016x}", table=[altered[j] for j in range(64)],
                    images=[[f"{w:016x}" for w in c.words] for c in altered.images()]))
                total += 1
    same("complete table grid", total, 1088)
    print(f"PASS  {total:,} one-wire programs, address and delay settings at {pitch} clocks per row")


def one_wire(out, rows):
    """Include pre-START and every raw, output and BUSY pin up to service."""
    groups = {}
    for r in rows:
        groups.setdefault(r["directory"], []).append(r)
    for name, group in groups.items():
        with reader(out / name / "replay") as read:
            for r in group:
                table = fold.Table(int(r["word"], 16), r.get("pitch", 28))
                run = demo_fold.Trial(r["x"], table, r["lag"], r["marker"]).install()
                signals = read(run)
                same("trace", parallel.identity(signals, run.job.periods), r["trace"])
                edits = table.word ^ fold_pins.GREATER.word
                m, = display(("fold", dict(x=r["x"], edits=f"{edits:016x}", lag=r["lag"],
                                           marker=r["marker"], pitch=table.pitch)))
                same("links", m["links"], r["wires"])
                for key in ("word", "pulses", "stops", "begin", "sample", "ticks", "selected", "answer", "expected"):
                    same(key, m[key], r[key])
                same("word", m["pc"], 4+(r["selected"] ^ 47)//2)
                same("tick in word", m["phase"], r["ticks"] % table.pitch)
                same("host resumes", m["release"], run.job.release)
                for key in ("pitch", "for_input", "for_all", "exposed"):
                    if key in r:
                        same(key, m[key], r[key])
                same("square", m["cells"][m["phase"]], r["selected"])
                for i, (card, chip, tr) in enumerate(zip(m["cards"], m["chips"], signals, strict=True)):
                    same("words", card["words"], r["images"][i])
                    same("START", card["count"], r["counts"][i])
                    for key, k in (("raw", 19), ("oe", 16), ("busy", 14)):
                        same(f"{i} {key}", chip[key], list(tr.column(k, k != 19)[:run.job.release+1]))
                channels = {
                    "add": [(0, 16), (1, 16), (2, 16), (3, 16), (5, 19)],
                    "marker": [(4, 16), (6, 19), (5, 16)],
                    "read": [(5, 16), (6, 19), (6, 14)],
                    "end": [(5, 16), (6, 19), (6, 14), (5, 14)],
                }
                for window, terms in channels.items():
                    columns(m["windows"][window], [(signals[i].column(k, k != 19), 0) for i, k in terms])


def autonomous(out, rows):
    """Compare the small browser interpreter with complete public histories."""
    groups = {}
    cases = {k: lag for k, _, _, lag in quiet_trials.cases()}
    for r in rows:
        groups.setdefault(r["directory"], []).append(r)
    for j, group in enumerate(groups.values()):
        with reader(out / f"quiet-{j}/replay") as read:
            for r in group:
                a, b, q = r["masks"]
                book = showcase.Directory(3, tuple(r["table"]))
                lag = cases.get(r["name"], 2 if r["certified"] else quiet.late_blocker)
                net = quiet.install(a, b, q, book, lag=lag)
                signals = read(parallel.Run(net))
                same("trace", parallel.identity(signals, net.periods), r["trace"])
                args = dict(left=a, right=b, accept=q, book="".join(map(str, book.eligible)),
                            late=lag is quiet.late_blocker)
                if lag != 2 and lag is not quiet.late_blocker:
                    args["wires"] = r["wires"]   # Extra timing controls, outside the interactive page.
                m, = display(("quiet", args))
                compare_words(m, r, net, signals)


def compare_words(m, r, net, signals, *, probe=False):
    same("links", m["links"], r["wires"])
    same("granted", m["granted"], r["grants"])
    same("first strobe", m["matches"][0], r["vacancy"])
    same("race", m["contacts"], r["contacts"])
    same("heard", [m["job"], m["crew"]], r["observed"])
    if not probe:
        same("intended", [m["goal"]["job"], m["goal"]["crew"]], r["choices"])
    same("sample", [m["sample"], m["answer"]], [r["sample"], r["answer"]])
    for i, (card, chip, tr) in enumerate(zip(m["cards"], m["chips"], signals, strict=True)):
        same("words", card["words"], [f"{w:016x}" for w in net.images[i].words])
        same("credits", card["count"], quiet_pins.start(net.plans[i]))
        for key, k in (("raw", 19), ("oe", 16), ("busy", 14)):
            same(f"{i} {key}", chip[key], list(tr.column(k, k != 19)[:581]))
    channels = {
        "grants": [(7,16,1),(8,19,0),(8,16,0),(2,16,0)],
        "job": [(13,19,0),(13,19,1),(13,16,0),(17,19,0)],
        "crew": [(17,19,0),(17,19,1),(18,19,1),(19,19,1),(21,19,0)],
        "result": [(21,19,0),(20,16,0),(21,19,1),(21,14,0)],
        "cleanup": [(12,16,1),(19,19,0),(19,19,1),(21,19,0),(19,14,0)],
    }
    if probe:
        channels["grants"] = [(6,16,1),(7,16,1),(8,19,0),(8,16,0),(13,19,0)]
        first = m["windows"]["grants"]["cursor"]
        high = next(t for t in range(first, first+8) if signals[8].column(19)[t] & 1)
        same("B2 first high", m["chips"][8]["hits"], [high])
    for name, terms in channels.items():
        columns(m["windows"][name], [(signals[i].column(k, k != 19), p) for i, k, p in terms])


def identify(out, rows):
    groups = {}
    for r in rows:
        groups.setdefault(r["directory"], []).append(r)
    for group, cases in groups.items():
        require(group in ("late", "steady"), "Unexpected timing class")
        late = group == "late"
        with reader(out / group / "replay") as read:
            for r in cases:
                run = dial_trials.make(r["name"], quiet.late_blocker if late else 2)
                net = run.job
                signals = read(run)
                same("trace", parallel.identity(signals, net.periods), r["trace"])
                model, = display(("identify", dict(advance=r["advance"], late=late)))
                same("three RX bits", model["replies"], dial_trials.read(signals, net))
                same("recorded RX bits", model["replies"], r["bits"])
                same("inferred rule", model["identified"], r["identified"])
                transfers = dial_trials.transfers(net, r["name"])
                for j, (m, row, one) in enumerate(zip(model["rounds"], r["rounds"], transfers, strict=True)):
                    part = [dial_trials.segment(tr, j, one.length) for tr in signals]
                    compare_words(m, dict(row, wires=quiet_images.wires(one)), one, part, probe=True)


def survive(out, rows):
    groups = {}
    for r in rows:
        ballot = showcase.Ballot(**r["ballot"])
        run = ballot.install()
        groups.setdefault(run.job.wires, []).append((r, run))
    for j, group in enumerate(groups.values()):
        with reader(out / f"vote-{j}/replay") as read:
            for r, run in group:
                chips = read(run)
                same("trace", parallel.identity(chips, run.job.periods), r["trace"])
                args = dict(r["ballot"])
                args["script"] = args.pop("wave")
                model, = display(("ballot", args))
                same("words", [s["words"] for s in model["steps"]], r["words"])
                same("result", model["result"], echo.decisions(r))
                same("contract", model["covered"], r["certified"])
                for i, (peer, trace) in enumerate(zip(model["steps"], chips, strict=True)):
                    n = len(peer["raw"])
                    stop = ACCEPT+n
                    same("wire contacts", peer["raw"], list(trace.column(19)[ACCEPT:stop]))
                    if peer["bad"]:
                        same("fault", peer["drive"], list(run.action[ACCEPT:stop]))
                        continue
                    same("retention", peer["end"], r["retained"][i])
                    same("drive", [x+2*y for x, y in zip(peer["drive"], peer["probe"], strict=True)],
                         list(trace.column(16, True)[ACCEPT:stop]))


def relay_check(out, r):
    roles = relay.Roles(r["pulse"], r["idle"])
    run = relay.install(roles)
    model, = display(("relay", dict(pulse=roles.pulse, idle=roles.idle)))
    with reader(out / "relay/replay") as read:
        traces = read(run)
        same("handoff evidence", relay.inspect(run, traces), r)
    same("nearest", model["best"], relay.repair(roles).pulse)
    same("word count", model["words"], sum(map(len, r["words"][:7])))
    for key in ("fault", "agrees", "publishes", "cold"):
        same(key, model[key], r[key])
    for j, (m, row) in enumerate(zip(model["trials"], r["rounds"], strict=True)):
        same("proposals", m["proposals"], row["proposals"])
        same("fault script", model["script"], row["wave"])
        same("status", m["result"], echo.decisions(row))
        same("words", [s["words"] for s in m["steps"]], r["words"])
        same("counts", [s["count"] for s in m["steps"]], row["counts"])
        same("covered", m["covered"], r["publishes"])
        start = ACCEPT+j*run.job.stride
        for i, (chip, trace) in enumerate(zip(m["steps"], traces, strict=True)):
            span = slice(start, start+len(chip["raw"]))
            same("wire contacts", chip["raw"], list(trace.column(19)[span]))
            if chip["bad"]:
                same("fault", chip["drive"], list(run.action[span]))
                continue
            same("retention", chip["end"], row["retained"][i])
            same("drive", chip["drive"], list(trace.column(16, True)[span]))
        for signal in m["lines"]:
            if signal["name"].startswith("Bank"):
                index = int(signal["name"] == "Bank B")
                actual = "".join(str((raw >> index) & 1) for raw in traces[7].column(19)[span])
                same("trace line", signal["values"], actual)


def grid(out):
    compiler, vvp = tool("iverilog"), tool("vvp")
    files = inputs(None, None)["rtl"]
    bridge = out / "bridge.sv"
    bridge.write_text(bridge_source(DEPTH))
    exe, log = compile_model(compiler, out, "rtl", [*files, bridge])
    save(out / "build.json", log)
    trace = EdgeTrace(out / "pins.bin")
    rows = []
    try:
        with QuadRTL(vvp, exe, record_limit=0, record_sink=trace) as chip:
            host = ReadyHost(QuadTransport(chip), depth=2)
            host.initialize()
            for mode in NEXT_CONVERSION:
                for gap in range(1, 9):
                    first = chip.cycle
                    image = hx711_image(mode, data_low_ticks=gap)
                    r = read_sample(host, chip, image, mode, -123456, 600, follow=True)
                    rows.append(dict(begin=first, end=chip.cycle, **r))
    finally:
        evidence = trace.close()
    save(out / "grid.json", rows)
    sensor(rows, list(EDGE.iter_unpack((out / "pins.bin").read_bytes())))
    same("grid trace", evidence["sha256"], "0adf9ad04cc5268347daeee832cab6543f4f9225422813d54fb4d2f7abceb0b7")
    save(out / "passed.json", evidence)
    print("PASS  All 24 sensor edits and their following reads")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("runs", type=Path, nargs="*")
    p.add_argument("--sensor-grid", metavar="FRESH_TAG")
    p.add_argument("--clock-grid", action="store_true")
    p.add_argument("--fold-grid", nargs="?", const=28, type=int, choices=(27, 28, 29))
    args = p.parse_args()
    if not args.runs and not args.sensor_grid and not args.clock_grid and not args.fold_grid:
        p.error("Give a replay directory or use --sensor-grid, --clock-grid or --fold-grid")
    if args.fold_grid:
        fold_grid(args.fold_grid)
    if args.clock_grid:
        clock_grid()
    for out in args.runs:
        r = json.loads((out / "passed.json").read_text())
        tested = clock_suites(out, r) if "result_sha256" in r else []
        if "speak" in r:
            speak(out, r["speak"])
            tested.append("UART to JTAG")
        if "sensor" in r:
            sensor(list(r["sensor"].values()))
            tested.append("sensor widths")
        if "clock" in r:
            clock(out, r["clock"])
            tested.append("clock-only listener")
        if "fold" in r:
            one_wire(out, r["fold"])
            tested.append("one-wire lookup and all pins")
        if "quiet" in r:
            autonomous(out, r["quiet"])
            tested.append("22-chip programs and all pins")
        if "identify" in r:
            identify(out, r["identify"])
            tested.append("three-round decoder and every local transfer")
        if "repair" in r:
            repair(out, r["repair"])
            tested.append("repair")
        if "relay" in r:
            relay_check(out, r["relay"])
            tested.append("handoff")
        if "vote" in r:
            survive(out, r["vote"])
            tested.append("vote")
        require(tested, "No demonstration results")
        print("PASS ", out, ", ".join(tested), flush=True)
    if args.sensor_grid:
        grid(fresh(args.sensor_grid))


if __name__ == "__main__":
    main()
