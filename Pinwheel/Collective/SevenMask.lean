import Pinwheel.Collective.SevenLane
import Pinwheel.Collective.SevenAgree

/-! Either a guard fixes the selected level on every save
or it factors through the other pin. Standalone waits can still
inspect both pins at any other time. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

variable {a : Nat} {p : Program} {s r : State a}
  {x y z : BitVec 2} {g h : List (BitVec 2)}

def flip (k : Fin 2) : Fin 2 := if k = 0 then 1 else 0

noncomputable def lane (p : Program) := (chosen p).cell.rxInput

def Open (p : Program) := (chosen p).guard.mask[(lane p).val] = false

theorem factors :
    ∀ (k : Fin 2) (m x y : BitVec 2), m[k.val] = false →
      x[(flip k).val] = y[(flip k).val] → x &&& m = y &&& m := by
  decide +kernel

theorem Once.observe (o : Once p s) (off : Open p)
    (other : x[(flip (lane p)).val] = y[(flip (lane p)).val])
    (on : s.current.isStream = true) : Seen s x y := by
  intro _
  change (s.current.guard.matches x) = (s.current.guard.matches y)
  rw [o.current on,Guard.matches,Guard.matches,factors _ _ _ _ off other]

theorem save_stream (on : gate s x = true) : s.current.isStream = true := by
  exact (captures_fields _ on).1

theorem Once.gates (o : Once p s) (off : Open p)
    (other : x[(flip (lane p)).val] = y[(flip (lane p)).val]) :
    gate s x = gate s y := by
  by_cases on : s.current.isStream = true
  · exact (o.observe off other on).gates
  simp [gate,State.captures,fill,on]

theorem masked :
    ∀ (k : Fin 2) (m x y : BitVec 2), m[k.val] = true →
      x &&& m = y → x[k.val] = y[k.val] := by
  decide +kernel

theorem Once.fixed (o : Once p s) (cond : ¬ Open p) (on : gate s x = true) :
    x[(lane p).val] = (chosen p).guard.expected[(lane p).val] := by
  have stream := save_stream on
  have cur := o.current stream
  have bit : (chosen p).guard.mask[(lane p).val] = true := by simpa [Open] using cond
  apply masked _ _ _ _ bit
  rw [← cur]
  have ready : (fill s 0 x).waitReady = true := by
    simp only [gate,State.captures,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at on
    rcases on.2 with low|wait
    · change s.current.guard.matches x = true
      have no : s.current.hasHighGuard = false := low.2
      cases h : s.current <;> simp [h,Instruction.isStream] at stream
      rename_i guard
      cases guard <;> simp [Instruction.guard,Instruction.hasHighGuard,h] at no ⊢
      simp [Guard.matches]
    exact wait.2
  exact eq_of_beq ready

end Pinwheel.Collective.Seven.Machine
