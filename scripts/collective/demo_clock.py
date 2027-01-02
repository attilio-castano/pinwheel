"""Program a second Pinwheel to hear only the first one's clock."""

from streaming_wire_cases import require

from .bench import pair
from .quiet_pins import start
from .sensor_clock import ACCEPT, READERS, Trial


def tour():
    for mode, value, reader, extra in (
            ("A128", -123456, "three", 0), ("A128", -123455, "three", 0),
            ("A64", -123455, "three", 1), ("A64", -123455, "four", 1),
            ("A64", -123455, "wait", 64)):
        yield reader, Trial(mode, value, READERS[reader], extra)


def claim(index, trial, reader, row):
    """Quote the actual replay, including mistakes, in the theorem for a pair."""
    value = row["value"] & 0xffffff
    label = row["observed"]
    name = "none" if label == "ambiguous" else f"(some .{label.lower()})"
    lookup = "intro y\n    cases y <;> decide +kernel" if name == "none" else "decide +kernel"
    tx, rx = ("[" + ", ".join("0x"+w for w in image) + "]" for image in row["images"])
    source, tap = trial.images()
    bits = "[" + ", ".join("true" if b == "1" else "false" for b in row["bits"]) + "]"
    plans = trial.plans((source, tap))
    sent, count = (start(plan) for plan in plans)
    return f"""
namespace Clock{index}
open Pinwheel.Collective.Sensor

-- Ready time relative to the START acceptance edge.
def trial : Trial := ⟨.{row["setting"].lower()}, 0x{value:06x}#24, .{reader},
  {row["ready"]-ACCEPT}, {row["lag"]}, {row["extra"]}⟩

-- Idle pins, words, START counts, pulse count, physical read times,
-- completion bounds and queued bits. Report times start at the frame.
def measured : Record :=
  ⟨⟨{source.idle_levels}, {source.idle_enabled}⟩, ⟨{tap.idle_levels}, {tap.idle_enabled}⟩,
    {tx},
    {rx},
    {sent}, {count}, {len(row["highs"])}, {row["times"]}, {row["sender"]}, {row["listener"]},
    {bits}⟩

example : Checked trial measured {name} := by
  apply check
  · decide +kernel
  · rw [Names]
    {lookup}

end Clock{index}
"""


def watch(out, vvp, exe, trials):
    rows, claims = [], ["import Pinwheel.Collective.SensorCheck\n"]
    print("I    Two chips, one PD_SCK tap. Only the sender sees DOUT.", flush=True)
    for reader, trial in trials:
        directory = f"clock-{len(rows)}"
        row = pair(vvp, exe, out, directory, trial)
        row.update(directory=directory, program=reader)
        claims.append(claim(len(rows), trial, reader, row))
        effect = "   wrong" if trial.label != row["observed"] else ""
        print(f"     {trial.setting:4s} {trial.value:+8d}   {reader:5s} +{trial.extra:2d}"
              f"   RX {row['bits']} → {row['observed']:9s}   done {row['listener']}{effect}")
        rows.append(row)
    if len(rows) > 1:
        require(rows[0]["host"] == rows[1]["host"], "Host pins changed with the low bit")
        require([row["observed"] for row in rows] == ["even", "odd", "B32", "A64", "A64"],
                "Clock tour no longer shows the timing failure and two repairs")
    else:
        row, = rows
        print(f"     Raw test ticks {row['times']}. Sender done {row['sender']}.")
        print(f"     {row['commands']} commands, {row['service']:,} occupied port clocks."
              " Host idle in [245,1240).")
    return rows, "".join(claims)
