import Pinwheel.Collective.AlternateSupply

/-! Every slow transmitter uses pin 0 for the bit and
pins 1 and 2 for two copies of its clock. Positions are
one through eight, counted from the reservation. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe

variable {bus t n j i f k d : Nat} {c : Cell} {p : Program} {h : Execution bus p}
variable {s : Source bus}

inductive Duty
  | early | cut | late
  deriving DecidableEq

def Duty.cell : Duty → Cell
  | .early => { lowDuration := 0, highDuration := 5, lowPins := {enabled := 6},
                 transmit := true, receive := true, txEnableMode := true }
  | .cut => { lowDuration := 2, highDuration := 3, highPins := {enabled := 6},
               transmit := true, receive := true, txEnableMode := true }
  | .late => { lowDuration := 4, highDuration := 1, lowPins := {enabled := 6},
                transmit := true, receive := true, txEnableMode := true }

def fast : Cell := {highDuration := 1, transmit := true, txEnableMode := true}

def Duty.passes : Duty → Nat → Bool
  | .early, i => decide (2 ≤ i ∧ i ≤ 7)
  | .cut, i => decide (i ≤ 3 ∨ i = 8)
  | .late, i => decide (6 ≤ i ∧ i ≤ 7)

variable {mode : Duty} {v : Fin 3}

theorem Duty.size (m : Duty) : Span.size m.cell = 8 := by
  cases m <;> rfl

theorem Duty.word (m : Duty) : ∀ last x : Bool, ∀ j : Fin 8,
    let level := (Span.pins m.cell last x)[j.val]?.getD {}
    (!level.enabled[0]) = (x || decide (j.val = 7)) ∧
    (!level.enabled[1]) = m.passes (j.val+1) ∧ (!level.enabled[2]) = m.passes (j.val+1) := by
  cases m <;> decide +kernel

theorem fast.word : ∀ last x : Bool, ∀ j : Fin 4,
    let level := (Span.pins fast last x)[j.val]?.getD {}
    (!level.enabled[0]) = (x || decide (j.val = 3)) := by
  decide +kernel

theorem Duty.length (m : Duty) (l x : Bool) : (Span.pins m.cell l x).length = 8 := by
  cases m <;> rfl

theorem Served.drive (go : Served s c t n) (jlt : j < n)
    (lt : d < (Span.pins c (decide (n = j+1)) (s.data j)).length) :
    (s.chip.run.state (t+Span.size c*j+1+d)).pins =
      (Span.pins c (decide (n = j+1)) (s.data j))[d]?.getD {} := by
  have fit : j < s.bits.length := go.length.symm ▸ jlt
  have x := go.run.output j fit
  rw [show s.data j = s.bits[j] from by simp [Source.data,fit]] at lt ⊢
  rw [←go.length] at lt ⊢
  rw [List.getElem?_eq_getElem lt,Option.getD_some]
  exact x.get d lt

end Pinwheel.Collective.Alternate
