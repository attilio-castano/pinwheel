import Pinwheel.Timing.Closure

open Pinwheel.Timing.Closure

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def main : IO Unit := do
  -- Fast hold and slow setup need not come from the same path or corner.
  let fast : Margin := ⟨-1745, 15200000⟩
  let slow : Margin := ⟨371303, 12289289⟩
  let window := joint 1000 fast [slow]
  ensure (window == ⟨2745, 12288289⟩ && joint 1000 slow [fast] == window) "corner intersection"
  ensure (window.accepts ⟨2745, 12288289⟩) "inclusive boundaries"
  ensure (!window.accepts ⟨2744, 20000⟩) "hold short by 1 fs"
  ensure (!window.accepts ⟨2745, 12288290⟩) "setup short by 1 fs"
  let good : Effect := ⟨20000, 100000⟩
  ensure (window.choose id [⟨2000, 4000⟩, good, ⟨30000, 90000⟩] == some good) "preference"
  ensure ((joint 0 fast [⟨5000, 1700⟩]).choose id [good, ⟨1700, 1700⟩] == none) "empty interval"
  let loop : HoldPath Nat := ⟨4, 4, -14009⟩
  let cross : HoldPath Nat := ⟨4, 5, -14009⟩
  let phase := fun i : Nat => if i == 4 then (15000 : Int) else 0
  ensure (loop.rephase phase == -14009 && cross.rephase phase == 991) "same versus different clocks"
  IO.println "Timing windows: corners, margins, infeasibility, selection and skew passed."
