import Pinwheel.Collective.FormulaArray

/-! Price both a decision by the requester and a decision known
privately at both ends of any deterministic interactive transcript. -/
namespace Pinwheel.Collective.Formula

open Classical Conversation Crossing

variable {A B X : Type} {v w : Bool} {n m : Nat}
variable {f : Query A} {g : Query B} {p : Index A} {q : Index B}

def Solves (f : Query A) (t : Tree A A) := ∀ y x, t.read y x = true ↔ f x y

variable {t : Tree A A}

theorem Exact.rank (u : Exact f p v) {l : List (A → Bool)}
    (cols : ∀ y, In l (fun x => f x y)) : (p.live v).length ≤ l.length := by
  let xs := p.live v
  have delta (i : Fin xs.length) : In l (fun x => p.norm x = xs.get i) := by
    apply (u.select id (mask := fun _ => True) _ (List.get_mem xs i)).iff
    · simp
    exact fun y => (cols y).iff (by simp)
  refine Span.triangular xs.get (fun j x => decide (p.norm x = xs.get j)) delta ?_ ?_
  · exact fun i => decide_eq_true (u.active _ (List.get_mem xs i))
  intro i j hit
  have same := of_decide_eq_true hit
  rw [u.active _ (List.get_mem xs i)] at same
  exact Nat.le_of_eq ((List.getElem_inj u.nodup).mp same)

theorem Exact.yes (u : Exact f p v) (ok : Solves f t) : (p.live v).length ≤ (rows true t).length := by
  apply u.rank
  intro y
  exact In.col (rows.read t y) (by intro x; simpa using ok y x)

theorem Exact.no (u : Exact f p v) (ok : Solves f t) : (p.live (!v)).length ≤ (rows false t).length := by
  apply u.negate.rank
  intro y
  exact In.col (rows.read t y) (by intro x; rw [Formula.neg,← ok y x]; simp)

theorem Exact.lower (u : Exact f p v) (ok : Solves f t) : bits p.reps.length ≤ t.depth := by
  apply (Crossing.Layers.room _ _).mpr
  cases v
  · exact Nat.le_trans (u.no ok) (Nat.le_trans (rows.bound _ _) t.size)
  exact Nat.le_trans (u.yes ok) (Nat.le_trans (rows.bound _ _) t.size)

theorem Exact.publicCost (u : Exact f p v) (many : 1 < p.reps.length) (ok : Solves f t)
    (pub : Public t) : bits p.reps.length+1 ≤ t.depth := by
  have a := u.yes ok
  have b := u.no ok
  have c := Nat.le_trans (rows.join pub) t.size
  apply Crossing.Layers.extra many
  have y := u.size
  have z := u.negate.size
  cases v <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] at * <;> omega

theorem Exact.bothCost (u : Exact f p v) (many : 1 < p.reps.length) (ok : Solves f t)
    (shared : Both t) : bits p.reps.length+1 ≤ t.depth := by
  obtain ⟨t',pub,same,agrees⟩ := Also.relabel shared
  rw [same]
  apply u.publicCost many _ pub
  intro y x
  rw [← agrees x y trivial trivial]
  exact ok y x

end Pinwheel.Collective.Formula
