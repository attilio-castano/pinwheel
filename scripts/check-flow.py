"""Check Flow from source declarations to connected pins.

Use a fresh --tag. --prove additionally checks the quoted claims in Lean.
--netlist and --models add the functional guard-03 comparison. The out-of-
budget delay must produce the wrong bit, with a clean transport receipt.
"""
from dataclasses import replace
import sys

from collective import duplex_install, echo, fabric_pins, fold, protocols, quiet, replay
from collective import sensor_clock, seven, showcase, source_check
from collective.checks import require
from collective.flow import Every, Hold, Script, Site, Wait, fabric, place
from collective.slots import ACCEPT
from collective.toolchain import ROOT

sys.path.insert(0, str(ROOT))
from examples.second_spare import radio
from examples.spread import spread


def readback():
    """Quote the same vocabulary in peripherals, dates and scheduled networks."""
    sources = [
        protocols.uart(), protocols.i2c(), protocols.spi(), protocols.jtag(),
        protocols.hx711("A64"), protocols.sni(5), protocols.sni(6),
        Script(Hold(1031, "0"), Every(6, at=3, until="", within=1, sample=1),
               Wait("-0", within=4), idle="-11"),
        *radio().scripts, *duplex_install.scripts(2), *fold.Table(0x123456789abcdef0).scripts(),
        *quiet.scripts(2, showcase.BOOK)[0], seven.ballot(True), seven.ballot(False, 3, True),
        echo.resident_script(),
        *sensor_clock.Trial("B32", -1, sensor_clock.Reader(align=True)).scripts(), *spread().scripts,
    ]
    text = [source_check.claim((s, s.compile()) for s in sources)]
    text.append("-- Keep the words and idle pins fixed, edit the source alone.")

    def reject(source, wrong):
        image = source.compile()
        pins = f"⟨{image.idle_levels}, {image.idle_enabled}⟩"
        words = source_check.words(image.words)
        other = f"(show Script from {source_check.quote(wrong)})"
        text.append(f"example : ({other}.read {words} {pins}).isSome = false := by decide +kernel")

    bit = Every(9, at=4, send=0, sample=1, until="01", within=4)
    for edit in (dict(at=3), dict(period=8), dict(send=1), dict(sample=0), dict(until="10"),
                 dict(within=3), dict(drain=True), dict(invert=True), dict(last=("0", "0"))):
        reject(Script(bit), Script(replace(bit, **edit)))
    reject(Script(bit), Script(bit, idle="1"))
    reject(Script(bit), Script(bit, fault=True))
    reject(Script(bit), Script(Hold(4), bit))
    reject(Script(Hold(1031, "0"), bit), Script(Hold(1030, "0"), bit))
    reject(seven.ballot(True), seven.ballot(False))
    reject(Script(Wait("10", within=14), bit), Script(Wait("10", within=15), bit))
    reject(protocols.jtag(5), protocols.jtag(4))
    return "\n".join(text)


CONTROLS = """
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def edit (f : Card 4 → Card 4) (i : Fin 4) :=
  if i = 3 then f (measured i) else measured i

-- The result bit alone does not certify the time of either operation.
example : ¬Isolated (edit fun r => { r with hits := r.hits * 2 }) 52 := by decide +kernel
example : ¬Isolated (edit fun r => { r with samples := r.samples * 2 }) 52 := by decide +kernel
example : ¬Isolated (edit fun r => { r with result := [false] }) 52 := by decide +kernel
example : ¬Summary measured 51 := by decide +kernel

-- An invented low at +1 breaks both the observed wait and the connection.
def glitch := edit fun r => { r with inputs := r.inputs - 4 }
example : ¬Wired glitch 52 := by decide +kernel
example : ¬Isolated glitch 52 := by decide +kernel

-- Identical digital history despite counting an output pad twice.
def duplicate := edit fun r => { r with wires := ⟨r.wires.x ++ r.wires.x, []⟩ }
example : Wired duplicate 52 := by decide +kernel
example : ¬Summary duplicate 52 := by decide +kernel
"""


def listen(job, traces, *, evidence=None):
    row = fabric_pins.inspect(job, traces, evidence=evidence)
    raw = traces[-1].column(19)[ACCEPT:ACCEPT+job.deadline+1]
    row["low"] = [i for i, pins in enumerate(raw) if not (pins & 1)]
    return row


def with_controls(job, traces, row):
    return fabric_pins.claim(job, traces, row) + CONTROLS


def cases():
    def reading(name, width, values, lag):
        a, b, c = values
        job = spread(width).load(dict(a=a, b=b, c=c, reader=1), lag=lag)
        claim = with_controls if name == "last" else fabric_pins.claim
        return replay.Case(name, job, "fabric", listen, claim)

    yield reading("last", 0, (7, 7, 7), 1)
    yield reading("split", 0, (0, 1, 0), dict(a=1, c=1))
    yield reading("band", 1, (0, 1, 0), dict(b=1))
    yield reading("equal", 0, (0, 0, 0), dict(b=1))
    yield reading("late", 0, (0, 1, 0), dict(a=2, c=2))

    def trial(name, job):
        return replay.Case(name, job, "fabric", fabric_pins.inspect, fabric_pins.claim)

    source = Site(Script(Every(3, at=1), Hold(9, "0"), Hold(9, "00")), outputs=("select", "data"))
    pick = Site(Script(Every(4, at=2, until="0", sample=1, within=20)), inputs=("select", "data"))
    yield trial("stretched", fabric(tx=source, rx=pick).load(dict(tx=3, rx=4)))

    loop = Site(Script(Wait("1", drive="0", within=1), Every(3, at=1, sample=0)),
                inputs=("self",), outputs=("self",))
    for name, count in (("empty", 0), ("feedback", 3), ("full", 64)):
        yield trial(name, fabric(one=loop).load(dict(one=count)))

    both = Site(Script(Every(4, at=2, drive=("-0", ""), last=("00", "0"), until="-", sample=0)),
                inputs=("x", "y"), outputs=("x", "y"))
    yield trial("both", fabric(one=both).load(dict(one=6)))

    # Same line and cadence. The second reader starts two ticks later.
    stamp = Site(Script(Every(3, at=1), Hold(4, "0")), outputs=("line",))
    sample = Every(3, at=1, sample=0)
    phase = fabric(tx=stamp, now=Site(Script(sample), inputs=("line",)),
                   later=Site(Script(*place(3, sample)), inputs=("line",)))
    for lag in (0, 1):
        yield trial(f"phase-{lag}", phase.load(dict(tx=0, now=3, later=3), lag=lag))


def verify(refs):
    for name, hit, at, bit in (("last", 25, 47, "1"), ("split", 4, 26, "0"),
                               ("band", 3, 28, "1"), ("equal", 3, 25, "1"), ("late", 5, 27, "1")):
        r = refs[name]
        require((r["hits"]["reader"], r["samples"]["reader"], r["rx"]["reader"]) ==
                ([hit], [at], bit), f"Wrong reading for {name}")
    # First-low-relative waveforms coincide despite a change of truth.
    require(refs["equal"]["low"] == list(range(3, 25)) and refs["late"]["low"] == list(range(5, 27)),
            "Missed collision")
    s = refs["stretched"]
    require(s["hits"]["rx"] == s["samples"]["rx"] == [12, 16, 20, 24] and s["rx"]["rx"] == "1110",
            "Guard and capture separated")
    for name, bits in (("empty", ""), ("feedback", "011"), ("full", "0"+"1"*63), ("both", "111111")):
        require(refs[name]["rx"]["one"] == bits, f"Wrong {name} response")
    for lag, pair in enumerate((("101", "001"), ("100", "101"))):
        r = refs[f"phase-{lag}"]
        require(r["hits"]["later"] == [0] and r["samples"]["now"] == [1, 4, 7] and
                r["samples"]["later"] == [3, 6, 9] and
                (r["rx"]["now"], r["rx"]["later"]) == pair, "Changed clock or reception")


def check(out, netlist, models, prove):
    replay.check(out, netlist, models, prove, cases(), verify, extra=dict(source=readback()))


if __name__ == "__main__":
    replay.main(__doc__, check)
