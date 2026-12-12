import Pinwheel.I2C.Latency
import Lean.Data.Json

/-! Reproduce the two-clock STOP echo from test/Latency.lean. The target
    counts falling edges on the wire and acknowledges both bytes. The two
    controllers differ only in the rule they use after releasing SDA. -/

open Lean Pinwheel

private def bit (b : Bool) : Char := if b then '1' else '0'

private def record (guarded : Bool) : IO Json := do
  let cfg : I2C.Config := ⟨1, 15⟩
  let mut s := I2C.initial cfg ⟨0x53, 0xa6⟩
  let mut target : I2C.Pins := {}
  let mut prev : I2C.Bus := {}
  let mut stage1 : I2C.Bus := {}
  let mut stage2 : I2C.Bus := {}
  let mut falls := 0
  let mut scl := ""
  let mut sda := ""
  let mut seen := ""
  let mut stop := none
  for clock in [:512] do
    if !I2C.busy s then break
    let command := I2C.pins s
    if command.scl == .low then
      if prev.scl then falls := falls + 1
      -- The first fall is at START. The ninth and eighteenth pulses are ACKs.
      target := {target with sda := if falls == 9 || falls == 18 then .low else .release}
    let bus := I2C.resolve command target
    if prev.scl && bus.scl && !prev.sda && bus.sda then stop := some clock
    scl := scl.push (bit bus.scl)
    sda := sda.push (bit bus.sda)
    seen := seen.push (bit stage2.sda)
    s := if guarded && s.phase == .stopFree then I2C.guardedStopFree s stage2
         else I2C.step cfg s stage2
    stage2 := stage1
    stage1 := bus
    prev := bus
  let expected := if guarded then I2C.Outcome.busFault else I2C.Outcome.success
  unless I2C.result s == some expected && stop.isSome && falls == 19 do
    throw (IO.userError "Expected both ACKs, STOP and the corresponding controller result")
  return Json.mkObj [("scl", toJson scl), ("sda", toJson sda), ("seen", toJson seen),
    ("stop", toJson stop), ("outcome", toJson (if guarded then "busFault" else "success"))]

def main : IO Unit := do
  let original ← record true
  let revised ← record false
  IO.println (Json.mkObj [("original", original), ("revised", revised)]).compress
