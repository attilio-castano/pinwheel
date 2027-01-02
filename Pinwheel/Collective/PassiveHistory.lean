import Pinwheel.Collective.PassivePath

/-! Single-polarity polling can ask any conjunction at each test.
Including the empty history, at least (q+1)^p possible histories
must fit in the worst-case time and hit budgets. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {E : Type} {sampleAt : E → Switches p → Panel p q}
variable {live : E → Fin p → Prop} {b : Trial p q}
variable {y r : Tree p q A} {x : E} {charge : Nat → Nat} {m d : Nat}
variable {P : Trial p q → Prop} {Path : Nat → Trial p q → Prop}

def High (u : Trial p q) := ∃ c, u = land c

def empty (p q : Nat) : Pattern p q :=
  fun _ => ⟨fun _ _ => False,fun _ _ => False⟩

def histories (t k : Nat) := quota (fun _ => 1) t k 0

theorem High.true : High (p := p) (q := q) (fun _ => True) := by
  refine ⟨empty p q,?_⟩
  funext z
  simp [empty,land,Cube.read]

theorem High.join (a : High u) (s : High b) : High (fun z => u z ∧ b z) := by
  obtain ⟨c,rfl⟩ := a
  obtain ⟨g,rfl⟩ := s
  exact ⟨_,both c g⟩

theorem history (varies : Changes f) (legal : r.legal High)
    (ok : ∀ z, r.runs z (f z) t k) : (q+1)^p ≤ histories t k := by
  have space := boxes p q
  rw [Nat.mul_pow] at space
  apply limit (sampleAt := sample) (live := fun e i => (e i).2 ≠ 0) (f := f)
    (charge := fun _ => 1) (Path := fun _ => High) space (Nat.pow_pos (Nat.pow_pos (by decide)))
    (fun _ w _ h => varies.atLive h w) High.true (fun _ _ _ => High.join) _ legal ok
  rintro _ _ ⟨c,rfl⟩
  rw [Nat.one_mul]
  exact few c

theorem quota.none (charge : Nat → Nat) (t d : Nat) :
    quota charge t 0 d = charge d := by
  induction t
  · rfl
  rename_i _ ih
  exact ih

theorem histories.one (t : Nat) : histories t 1 = t+1 := by
  induction t
  · rfl
  rename_i t ih
  unfold histories at *
  rw [quota,quota.none,ih,Nat.add_comm]

end Pinwheel.Collective.Passive
