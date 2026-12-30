import Pinwheel.Collective.SkewIndex

/-! Four release masks, each repeated every twelve ticks.
Use the earliest slow reservation as time origin here.
The first A aperture is five clocks later. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Alternate (Served Source Spare released high)

variable {bus f t n j i d q r k : Nat} {p : Program} {h : Execution bus p}
variable {s : Source bus} {v : Fin 3} {sp : Spare bus} {lag : Lag}

inductive Duty
  | openA | closeA | openB | closeB
  deriving DecidableEq

def Duty.start : Duty → Nat
  | .openA => 0
  | .closeA | .openB => 2
  | .closeB => 3

def Duty.cell : Duty → Cell
  | .openA => {lowDuration := 3, highDuration := 6, lowPins := {enabled := 6},
                 transmit := true, receive := true, txEnableMode := true}
  | .closeA => {lowDuration := 3, highDuration := 6, highPins := {enabled := 6},
                  transmit := true, receive := true, txEnableMode := true}
  | .openB => {lowDuration := 7, highDuration := 2, lowPins := {enabled := 6},
                 transmit := true, receive := true, txEnableMode := true}
  | .closeB => {lowDuration := 8, highDuration := 1, highPins := {enabled := 6},
                  transmit := true, receive := true, txEnableMode := true}

def Duty.passes : Duty → Nat → Bool
  | .openA, i => decide (5 ≤ i ∧ i ≤ 11)
  | .closeA, i => decide (i ≤ 4 ∨ i = 12)
  | .openB, i => decide (9 ≤ i ∧ i ≤ 11)
  | .closeB, i => decide (i ≤ 9 ∨ i = 12)

def fast : Cell := {highDuration := 3, transmit := true, txEnableMode := true}

variable {mode : Duty}

theorem Duty.size (m : Duty) : Span.size m.cell = 12 := by
  cases m <;> rfl

theorem Duty.bounds (m : Duty) : m.start ≤ 3 ∧ 3 ≤ m.cell.lowDuration.val ∧
    m.cell.lowDuration.val ≤ 8 := by
  cases m <;> decide

theorem Duty.word (m : Duty) : ∀ last x : Bool, ∀ j : Fin 12,
    let level := (Span.pins m.cell last x)[j.val]?.getD {}
    (!level.enabled[0]) = (x || decide (j.val = 11)) ∧
    (!level.enabled[1]) = m.passes (j.val+1) ∧ (!level.enabled[2]) = m.passes (j.val+1) := by
  cases m <;> decide +kernel

theorem fast.word : ∀ last x : Bool, ∀ j : Fin 6,
    let level := (Span.pins fast last x)[j.val]?.getD {}
    (!level.enabled[0]) = (x || decide (j.val = 5)) := by
  decide +kernel

theorem Duty.length (m : Duty) (l x : Bool) : (Span.pins m.cell l x).length = 12 := by
  cases m <;> rfl

end Pinwheel.Collective.Skew
