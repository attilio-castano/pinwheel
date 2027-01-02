import Pinwheel.Collective.FiveSymmetry

/-! A fixed list of scalar comparisons avoids quantifying over functions
in the kernel check. Each number from zero to eight names a column. -/
namespace Pinwheel.Collective.Five

open Colors

variable {p : Machine} {g : Test} {w : List Test} {x y : State} {q : View Nat}

def number (a b c : Bool) : Fin 9 :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+1,by cases a <;> cases b <;> cases c <;> decide⟩

def column (t : Fin 9) : Test :=
  if t.val = 0 then .low
  else .ask fun i => (t.val-1).testBit i.val

def sameGroup (x y : State) (s : Bool) :=
  x.atSlot s none == y.atSlot s none &&
  x.atSlot s (some 0) == y.atSlot s (some 0) &&
  x.atSlot s (some 1) == y.atSlot s (some 1) &&
  x.atSlot s (some 2) == y.atSlot s (some 2)

def agree (x y : State) := x.spent == y.spent && sameGroup x y true && sameGroup x y false

theorem number_eq (a b c : Bool) :
    column (number a b c) = .ask (trio a b c) := by
  cases a <;> cases b <;> cases c <;> unfold column <;> rw [if_neg (by decide)] <;>
    congr 1 <;> funext i <;> rcases three i with rfl | rfl | rfl <;> rfl

theorem named (g : Test) : ∃ t, column t = g := by
  cases g
  · exact ⟨0,rfl⟩
  rename_i a
  exact ⟨number (a 0) (a 1) (a 2),by rw [number_eq,← expand a]⟩

theorem slots {s : Bool} (h : sameGroup x y s) :
    ∀ i, x.atSlot s i = y.atSlot s i := by
  simp [sameGroup] at h
  rintro (_|i)
  · exact h.1.1.1
  rcases three i with rfl | rfl | rfl <;> simp [h]

theorem equal (h : agree x y) : x = y := by
  simp only [agree,Bool.and_eq_true,beq_iff_eq] at h
  have fields : x.atSlot = y.atSlot := by
    funext s i
    cases s
    · exact slots h.2 i
    exact slots h.1.2 i
  cases x
  cases y
  congr 1
  exact h.1.1

def lose : State := ⟨fun _ _ => 1,true⟩

instance (p : Machine) (i j : Nat) (s t : Bool) : Decidable (live p i j s t) := by
  unfold live
  infer_instance

instance (p : Machine) (i j : Nat) (s t : Bool) : Decidable (tight p i j s t) := by
  unfold tight
  infer_instance

instance (p : Machine) (x : State) (g : Test) : Decidable (eligible p x g) := by
  unfold eligible
  infer_instance

theorem badReturn (h : terminal x) : agree x lose := by
  simp [agree,lose,sameGroup,h.1,h.2]

end Pinwheel.Collective.Five
