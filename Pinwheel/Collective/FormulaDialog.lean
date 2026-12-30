import Pinwheel.Collective.FormulaRank

/-! The index itself attains the lower bound, including the
case where both participants must know the result. -/
namespace Pinwheel.Collective.Formula

open Classical Conversation Crossing

variable {A B X : Type} {v w : Bool} {n m : Nat}
variable {f : Query A} {g : Query B} {p : Index A} {q : Index B}

theorem Exact.protocol (u : Exact f p v) (s : Bool) : ∃ t : Tree A A, Solves f t ∧
    t.depth = bits p.reps.length + s.toNat ∧ (s → Both t) := by
  let tag := fun y => p.reps.idxOf (p.norm y)
  have fit (y) : tag y < p.reps.length := List.idxOf_lt_length_iff.mpr (u.trim y)
  let decode := fun j : Nat => p.reps[j]?.getD p.zero
  let r := fun j x => decide (f x (decode j))
  refine ⟨send s (bits p.reps.length) tag r,?_,send.length,?_⟩
  · intro y x
    have read : decode (tag y) = p.norm y := by
      unfold decode
      rw [List.getElem?_eq_getElem (fit y)]
      exact List.getElem_idxOf (fit y)
    have size := (Crossing.Layers.room _ _).mp (Nat.le_refl (bits p.reps.length))
    rw [send.read y x (Nat.lt_of_lt_of_le (fit y) size)]
    simp only [r,decide_eq_true_eq,read,u.reduce]
  intro yes
  rw [yes]
  exact send.common.also _ _

theorem Rated.cost {a : Count} (valid : Rated f a) (many : 1 < a.classes) (s : Bool) :
    (∃ t : Tree A A, Solves f t ∧ t.depth = bits a.classes + s.toNat ∧ (s → Both t)) ∧
    ∀ t : Tree A A, Solves f t → (s → Both t) → bits a.classes + s.toNat ≤ t.depth := by
  obtain ⟨p,u,eq⟩ := valid
  rw [←eq] at many ⊢
  refine ⟨u.protocol s,?_⟩
  intro t ok shared
  cases s
  · exact u.lower ok
  exact u.bothCost many ok (shared rfl)

end Pinwheel.Collective.Formula
