"""Program a second Pinwheel to hear only the first one's clock."""

import re

from streaming_wire_cases import require

from .bench import pair
from .quiet_pins import start
from .sensor_clock import ACCEPT, READERS, Reader, Trial, check_code


def parse_reader(name):
    """Presets, a maximum delay for synthesis, or first/period/count with an optional reference."""
    if name in READERS:
        return READERS[name]
    matched = re.fullmatch(r"fast/([0-9]{1,2})", name)
    if matched:
        bound = int(matched[1])
        require(bound <= 64, "Choose a design delay from 0 to 64")
        return Reader.fastest(bound)
    matched = re.fullmatch(r"([0-9]{1,3})/([0-9]{1,3})/([0-9]{1,2})(?:/(wait|full))?", name)
    require(matched, "Choose three, early, four, wait, full, fast/D or FIRST/PERIOD/COUNT[/wait|/full]")
    first, stride, samples, origin = matched.groups()
    return Reader(int(first), int(stride), int(samples), 24 if origin == "full" else 0, origin == "wait")


def lean_plan(reader):
    ref = "data" if reader.prefix else "edge" if reader.align else "timer"
    return f"⟨.{ref}, {reader.first}, {reader.stride}, {reader.samples}, by decide⟩"


def bools(word):
    return "[" + ", ".join("true" if b == "1" else "false" for b in word) + "]"


def label(value):
    return "none" if value in (None, "ambiguous") else f"(some .{value.lower()})"


def rating(verdict):
    c = verdict["boundary"]
    failure = "none"
    if c is not None:
        failure = (f"some ⟨.{c['a'].lower()}, {c['i']}, .{c['b'].lower()}, {c['j']}, "
                   f"{bools(c['word'])}⟩")
    return f"⟨.{verdict['margin']}, {bools(verdict['key'])}, {label(verdict['answer'])},\n    {failure}⟩"


def tour():
    for mode, value, reader, extra in (
            ("A128", -123456, "three", 0), ("A128", -123455, "three", 0),
            ("A64", -123455, "three", 1), ("A64", -123455, "four", 1),
            ("A64", -123455, "wait", 64)):
        yield reader, Trial(mode, value, READERS[reader], extra)


def claim(index, trial, reader, row):
    """Quote the actual replay, including mistakes, in the theorem for a pair."""
    value = row["value"] & 0xffffff
    name = label(row["observed"])
    lookup = "intro y\n      cases y <;> decide +kernel" if name == "none" else "decide +kernel"
    require(Reader(**row["reader"]) == trial.reader == parse_reader(reader), "Different listener parameters")
    plan = lean_plan(trial.reader)
    optimal = ""
    if reader.startswith("fast/"):
        d = int(reader.split("/")[1])
        optimal = f"\n-- See Sensor.optimal for the matching lower bound.\nexample : trial.reader = fastest {d} := by rfl\n"
    tx, rx = ("[" + ", ".join("0x"+w for w in image) + "]" for image in row["images"])
    source, tap = trial.images()
    bits = bools(row["bits"])
    plans = trial.plans((source, tap))
    sent, count = (start(plan) for plan in plans)
    return f"""
namespace Clock{index}
open Pinwheel.Collective.Sensor

-- Ready time relative to the START acceptance edge.
def trial : Trial := ⟨.{row["setting"].lower()}, 0x{value:06x}#24, {plan},
  {row["ready"]-ACCEPT}, {row["lag"]}, {row["extra"]}⟩
{optimal}
-- Idle pins, words, START counts, pulse count, physical read times,
-- completion bounds and queued bits. Report times start at the frame.
def measured : Record :=
  ⟨⟨{source.idle_levels}, {source.idle_enabled}⟩, ⟨{tap.idle_levels}, {tap.idle_enabled}⟩,
    {tx},
    {rx},
    {sent}, {count}, {len(row["highs"])}, {row["times"]}, {row["sender"]}, {row["listener"]},
    {bits}⟩

-- The delay margin, compressed code, decoded answer and first collision.
def report : Rating :=
  {rating(row["rating"])}

example : trial.label = .{row["expected"].lower()} := by decide +kernel
example : {"" if row["rating"]["covered"] else "¬"}report.margin.covers trial.extra := by decide +kernel

example : Rated trial measured {name} report := by
  apply rate
  · apply check
    · decide +kernel
    · rw [Names]
      {lookup}
  · decide +kernel
  · decide +kernel

end Clock{index}
"""


def watch(out, vvp, exe, trials):
    rows, claims = [], ["import Pinwheel.Collective.SensorCertificate\nimport Pinwheel.Collective.SensorFast\n"]
    print("I    Two chips, one PD_SCK tap. Only the sender sees DOUT.", flush=True)
    for reader, trial in trials:
        directory = f"clock-{len(rows)}"
        row = pair(vvp, exe, out, directory, trial)
        score = check_code(trial, row)
        row.update(directory=directory, program=reader, rating=score)
        claims.append(claim(len(rows), trial, reader, row))
        status = score["answer"] if score["covered"] else "outside guarantee"
        print(f"     {trial.setting:4s} {trial.value:+8d}   {reader:5s} +{trial.extra:2d}"
              f"   RX {row['bits']} → table {row['observed']:9s}   code {score['key']} → {status}"
              f"   done {row['listener']}")
        rows.append(row)
    require(rows, "Empty clock schedule")
    if len(rows) > 1:
        require(rows[0]["host"] == rows[1]["host"], "Host pins changed with the low bit")
        require([row["observed"] for row in rows] == ["even", "odd", "B32", "A64", "A64"],
                "Clock tour no longer shows the timing failure and two repairs")
    else:
        row, = rows
        r, result = trial.reader, row["rating"]
        origin = " · wait for rise 25" if r.align else " · 24 prefix samples" if r.prefix else ""
        print(f"     First {r.first} · period {r.stride} · {r.samples} samples{origin}")
        print(f"     Raw test ticks {row['times']}. Sender done {row['sender']}.")
        limits = {"blind": "Cannot distinguish all four settings on time",
                  "nominal": "All four settings on time only",
                  "one": "All four settings with zero or one extra tick",
                  "aligned": "All four settings at any finite delay, subject to the read deadline"}
        print("     " + limits[result["margin"]] + ". The host reads and decodes the word later.")
        c = result["boundary"]
        if c:
            print(f"     First collision · {c['a']} +{c['i']} and {c['b']} +{c['j']} both give {c['word']}.")
        if result["covered"] and trial.setting == "A64":
            edge = trial.ready+244+trial.lag+trial.extra+24
            if edge > row["listener"]:
                print(f"     RX is complete {edge-row['listener']} clocks before rise 27 reaches the tap.")
        print(f"     {row['commands']} commands, {row['service']:,} occupied port clocks."
              " Host idle in [245,1240).")
    return rows, "".join(claims)
