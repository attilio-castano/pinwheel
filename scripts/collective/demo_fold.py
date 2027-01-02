"""An operand, an instruction bit and one tick. Each can break a tie."""
from dataclasses import dataclass
import re

from streaming_wire_cases import require

from . import fold, fold_pins, parallel, quiet_images
from .bench import simulate


NAMED = {
    "greater": fold_pins.GREATER,
    "parity": fold_pins.ODD,
    "equal": fold.Table.of(lambda x: (x & 7) == (x >> 3)),
    "carry": fold.Table.of(lambda x: (x & 7) + (x >> 3) >= 8),
    "majority": fold.Table.of(lambda x: x.bit_count() >= 4),
}


def parse(text):
    if text in NAMED:
        return NAMED[text]
    require(re.fullmatch(r"[0-9a-fA-F]{16}", text),
            "Choose greater, parity, equal, carry, majority or 16 hexadecimal digits")
    return fold.Table(int(text, 16))


@dataclass(frozen=True)
class Trial:
    x: int
    table: fold.Table
    lag: int = 2
    marker: int = 2
    name: str = "trial"

    def __post_init__(self):
        require(fold.natural(self.x) and self.x < 64, "Expected a six-bit input")
        require(fold.natural(self.lag) and self.lag <= 2, "Choose 0–2 clocks for --lag")
        require(fold.natural(self.marker) and self.marker <= 3, "Choose 0–3 clocks for --marker")

    def install(self):
        def delay(i, j):
            return self.marker if (i, j) == (4, fold.RX) else self.lag
        return parallel.Run(self.table.install(self.x, lag=delay))


def tour():
    table = NAMED["greater"]
    return (Trial(18, table, name="tie"),
            Trial(19, table, name="input"),
            Trial(18, fold.Table(table.word ^ (1 << 18)), name="program"),
            Trial(18, table, 0, 2, "edge"),
            Trial(18, table, 0, 3, "late"))


def claim(index, job, row):
    """The selected physical bit may be wrong even with normal completion."""
    target = str(bool(row["expected"])).lower()
    actual = str(bool(row["answer"])).lower()
    differs = "" if row["expected"] == row["answer"] else f"""
-- Normal completion with the wrong answer.
example : ¬Returns rule address0 board {target} := by
  rw [only]
  decide +kernel
"""
    return f"""
namespace Fold{index}
open Pinwheel.Collective.SingleBus

-- Bit x is the intended answer for the six-bit address x.
def rule : Table := fun x => (0x{row["word"]}#64).getLsbD x.val
def address0 : Address := {row["x"]}
def board : Board :=
  ⟨fun i j => if i = 4 ∧ j = 6 then {row["marker"]} else {row["lag"]}, by decide +kernel⟩

def ports := List.finRange 7

-- Idle levels, enables, actual START counts and uploaded words.
example : ports.map (fun i =>
    let c := image rule i
    [c.program.idle.levels.toNat,c.program.idle.enabled.toNat,count address0 i] ++
    c.words.map BitVec.toNat) =
    {quiet_images.cards(job)} := by decide +kernel

-- Every source port, output and delay on each of the two inputs.
example : ports.map (fun i =>
    let p := links board i
    [p.x,p.y].map fun line => line.map fun tap => [tap.chip.val,tap.pin.val,tap.delay]) =
    {quiet_images.wires(job)} := by decide +kernel

example : (ports.take 5).map (lead address0 board) = {row["pulses"]} ∧
    ports.map (stop address0 board) = {row["stops"]} ∧
    (origin address0 board, sample address0 board, readOffset address0 board) =
      ({row["begin"]}, {row["sample"]}, {row["ticks"]}) ∧
    rule address0 = {target} ∧ boardBit board address0 = {row["selected"]} := by
  decide +kernel

-- Unique Ready run through state 2480, all complete and one queued bit.
example : Returns rule address0 board {actual} := by
  apply (only _ _ _ _).mpr
  decide +kernel
{differs}
end Fold{index}
"""


def perform(out, tools, trials, claims):
    groups = {}
    for trial in trials:
        run = trial.install()
        groups.setdefault(run.job.wires, []).append((trial, run))
    checks, rows = ["import Pinwheel.Collective.SingleBusClosed\n"], []
    print("II   Seven chips, one wire. Six START bits select one of 64 answers.", flush=True)
    for i, group in enumerate(groups.values()):
        name = f"fold-{i}"
        results = simulate(out, tools, name, [run for _, run in group])
        for (trial, run), traces in zip(group, results, strict=True):
            job = run.job
            row = fold_pins.inspect(traces, job, trial.table, trial.x)
            row.update(name=trial.name, directory=name, lag=trial.lag, marker=trial.marker,
                       trace=parallel.identity(traces, job.periods), wires=quiet_images.wires(job),
                       images=[[f"{x:016x}" for x in image.words] for image in job.images])
            rows.append(row)
            checks.append(claim(len(rows), job, row))
            print(f"     {trial.name:7s}  {trial.x:06b}  {trial.table.word:016x}"
                  f"  read {row['sample']}  address {row['selected']:2d}  RX {row['answer']}")
            if not row["certified"]:
                note = "WRONG" if row["expected"] != row["answer"] else "same answer"
                print(f"       Marker delay 3, outside 0–2. Expected {row['expected']}. {note}, all completed.")
    if len(rows) > 1:
        require([r["answer"] for r in rows] == [0, 1, 1, 0, 1], "Expected the three edits")
        print("     One input bit, one uploaded bit or one late clock can each break the tie.")
    else:
        r, = rows
        print(f"     Pulses {r['pulses']}. Table at {r['begin']}. Offset {r['ticks']} after propagation.")
    c = rows[0]["cost"]
    print(f"     {c['words']} words, {c['commands']} commands. No TX, one RX. Host idle in [245,2480).")
    print(f"     {c['service']:,} active port clocks. {c['wall']:,} clocks from cold through release.")
    claims.add("fold", "".join(checks))
    return rows
