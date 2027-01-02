import Pinwheel.Collective.FlowQuietTrace
import Lean.Data.Json

/-! Small install vectors derived from the same definitions as Machine.solve.
Compare independently with scripts/collective/quiet_images.py. -/

open Pinwheel.Collective.Flow.Quiet.Machine

private def columnRow (seed j : Nat) :=
  (List.range 3).foldl (fun row i =>
    row + 2^i * ((seed+37*i).testBit j).toNat) 0

private def vector (seed : Nat) :=
  let d : Desk := ⟨seed%64,(19*seed+7)%64,(List.range 7).map (columnRow seed),.ofNat 16 seed⟩
  let lag : Lags := fun (src,pad) dst =>
    .ofNat 3 (seed + ports.idxOf src + 2*pad.val + ports.idxOf dst)
  let cards := ports.map fun i =>
    let code := image d i
    [code.program.idle.levels.toNat,code.program.idle.enabled.toNat,count d i] ++
      code.words.map BitVec.toNat
  let wiring := ports.map fun i =>
    ([0,1] : List (Fin 2)).map fun k =>
      (taps lag i k).map fun j => [ports.idxOf j.chip,j.pin.val,j.delay]
  Lean.Json.mkObj [
    ("desk", Lean.toJson ([d.a,d.b,d.mask.val] ++ d.book)),
    ("cards", Lean.toJson cards),
    ("wires", Lean.toJson wiring),
    ("contacts", Lean.toJson [selected d,winner d,vacancyTime d lag,
      receiveTime d lag,(answer d).toNat])]

def main : IO Unit := do
  for seed in List.range 128 do IO.println (vector seed).compress
