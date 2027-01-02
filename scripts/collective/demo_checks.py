"""Collect the independent Lean checks for all selected demonstrations."""
import re
import shutil
import time

from process_group import run_captured
from streaming_8x4_tt_rehearsal import digest

from streaming_wire_cases import require

from .toolchain import ROOT


SCOPE = {
    "source": "Flow declarations, decoded timing fields, pin effects, idle and exact image words",
    "fabric": "Flow readback, taps, unique Ready execution, poll and capture edges, completion and queued RX",
    "speak": "UART, I²C, SPI and JTAG words against Flow and the protocol compilers",
    "sensor": "Both sensor uploads per trial against Flow and the sensor compiler",
    "clock": "Sensor and listener programs, closed Ready execution, RX, delay margin and first collision if any",
    "board": "Uploaded words, launches, wiring, two separate Ready lookups and four ballot decisions. "
             "Warm reloads and the missing-trigger timeout are checked in RTL.",
    "dates": "Date equations, installed words, counts, taps and unique Ready run through the read deadline",
    "collision": "Unique Ready execution returning equality despite two different dates",
    "fold": "Seven images, six START bits, 42 taps, exact queued bit, exposed inputs and choice of timing",
    "repair": "Greedy job, crew and answer specification for the scheduled network",
    "quiet": "Images and selection, plus Ready RX for supported paths and the B1 → B2 slip",
    "identify": "Each transfer and the decoder. RTL separately checks reuse.",
    "vote": "Installed words, closed Ready execution, contacts and local decisions through the deadline",
    "relay": "Installed words and two Ready elections through RELEASE and relaunch",
}


def packed(samples, width):
    require(all(0 <= x < 1 << width for x in samples), "Pin group out of range")
    return sum(x << (width*t) for t, x in enumerate(samples))


def words(values):
    return "[" + ", ".join(f"0x{x:016x}" for x in values) + "]"


def personalities(cases):
    images = dict(uart="StreamingUART.image {quarterMinusFour := 0}",
                  i2c_read="StreamingReady.i2cImage .standard",
                  spi="Streaming.spiImage 3", jtag="Streaming.jtagImage 3")
    require([r["case"] for r in cases] == list(images), "Expected UART, I2C, SPI and JTAG")
    checks = ["import Pinwheel.Program.StreamingUART", "open Pinwheel.Program",
              "-- Compare the four uploaded word lists to the Lean compilers."]
    for r in cases:
        checks.extend([f"example : ({images[r['case']]}).words =",
                       f"    {words(r['image'])} := by decide +kernel"])
    return "\n".join(checks)


def sensor_images(pair):
    checks = ["import Pinwheel.Collective.SensorSource", "open Pinwheel.Collective.Sensor",
              "open Pinwheel.Program.StreamingReady",
              "-- The physical low gap is the second half of the data cell.",
              "def readAt (mode : Mode) (gapMinusOne : Fin 256) :=",
              "  mode.source.set 1 { data with high := gapMinusOne }.op"]
    for name in ("baseline", "trial"):
        r = pair[name]
        mode, ticks = r["next_conversion"], r["low_cycles"][0]
        require(mode in ("A128", "B32", "A64") and 1 <= ticks <= 256, "Invalid sensor parameters")
        checks.extend([f"example : (readAt .{mode.lower()} {ticks-1}).map encode =",
                       f"    {words(r['words'])} := by decide +kernel",
                       "example : Mode.a128.image.words =",
                       f"    {words(r['following']['words'])} := by decide +kernel"])
    return "\n".join(checks)


class Checks:
    def __init__(self):
        self.modules = set()
        self.cases = []
        self.scope = {}

    def add(self, name, text, *, kind=None):
        modules = set()
        lines = text.strip().splitlines()
        while lines and lines[0].startswith("import "):
            module = lines.pop(0).split(" ", 1)[1]
            require(re.fullmatch(r"Pinwheel(?:\.[A-Za-z0-9_]+)+", module), "Invalid check import")
            modules.add(module)
        case = len(self.cases)+1
        body = "\n".join(lines).strip()
        require(modules and re.search(r"^example[ (]", body, re.MULTILINE), "Empty Lean check")
        self.scope[name] = SCOPE[kind or name]
        self.modules.update(modules)
        self.cases.append(f"namespace Replay{case}\n\n-- {self.scope[name]}\n{body}\n\nend Replay{case}\n")

    def write(self, out, reports):
        require(self.modules and self.cases and self.scope.keys() == reports.keys(), "Missing checks")
        imports = "".join(f"import {m}\n" for m in sorted(self.modules))
        path = out / "Check.lean"
        with path.open("x", encoding="utf-8") as stream:
            stream.write(imports + "\n" + "\n".join(self.cases))
        return dict(file=path.name, sha256=digest(path), checked=False,
                    scope=self.scope.copy(), modules=sorted(self.modules), sections=len(self.cases))


def sources(modules):
    """Inventory local proof sources by the same import convention as the foundation audit."""
    from lean_libraries import IMPORT
    result = {f: digest(ROOT / f) for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
    queue = list(modules)
    while queue:
        name = queue.pop()
        path = name.replace(".", "/")+".lean"
        if name.startswith("Pinwheel.") and path not in result:
            result[path] = digest(ROOT / path)
            queue.extend(IMPORT.findall((ROOT / path).read_text()))
    return result


def prove(out, receipt):
    """Build locally, then check exactly the generated file. Retain failed attempts."""
    lake = shutil.which("lake")
    require(lake, "Install the Lean version in lean-toolchain and put lake on PATH to use --prove")
    path = out / receipt["file"]
    modules = receipt["modules"]
    before = sources(modules)
    require(digest(path) == receipt["sha256"], "Changed Check.lean")
    commands = []

    def run(name, *args):
        command = ["env", "LEAN_NUM_THREADS=1", lake, "--no-cache", *args]
        log = out / (name + ".log")
        start = time.monotonic()
        result = run_captured(command, cwd=ROOT, timeout=600, log_path=log)
        elapsed = round(time.monotonic()-start, 3)
        require(result.returncode == 0, f"{name} failed, see {log}\n" + (result.stdout + result.stderr)[-950:])
        commands.append(dict(command=command, seconds=elapsed, log=log.name, sha256=digest(log)))
        return result.stdout.strip()

    version = run("lean-version", "env", "lean", "--version")
    expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(re.search(r"Lean \(version " + re.escape(expected) + r"(?:,|\s)", version),
            f"Expected Lean {expected}, got {version}")
    print(f"LEAN {expected}   Building the selected modules locally", flush=True)
    run("lean-build", "--rehash", "build", *modules)
    print("     Checking Check.lean", flush=True)
    run("lean-check", "env", "lean", "-DwarningAsError=true", str(path))
    require(before == sources(modules) and receipt["sha256"] == digest(path), "Proof inputs changed")
    for scope in dict.fromkeys(receipt["scope"].values()):
        print("    ", scope)
    return dict(receipt, checked=True, version=version, sources=before, commands=commands)
