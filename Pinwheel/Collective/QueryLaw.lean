import Pinwheel.Collective.QueryParameters

/-! Exact canonical widths for every question about window failures, with
one indicator of whether the unmarked paths need separate wires. -/
namespace Pinwheel.Collective.Query

open Classical Crossing

variable {A B X : Type} {n k m d : Nat} {f : Rows n → A}
variable {s : Rows n} {i : Fin n} {j : Fin k}

noncomputable def weight (f : Rows n → A) (k m extra : Nat) (s : Rows n) :=
  if Support f s then k^size s * (size (Private f s)*m + extra) else 0

noncomputable def price (f : Rows n → A) (k m extra : Nat) := total (weight f k m extra)

variable {r t : Nat}

theorem priced (f : Rows n → A) (k m : Nat) : Whole (Term f k m) (price f k m 1) := by
  apply counted region
  intro s
  by_cases h : Support f s
  · rw [weight,if_pos h]
    apply enumerate ((paths s k).prod (Pooling.optional (labels f s m))) _
      (fun d => make h d.1 d.2) _ (make.present h)
    intro u v eq
    exact Prod.ext (make.unique eq).1 (make.unique eq).2
  rw [weight,if_neg h]
  refine ⟨[],List.nodup_nil,rfl,?_⟩
  intro v
  have ne : region v ≠ s := fun eq => h (eq ▸ (show Support f (region v) from v.support))
  simp [ne]

theorem timedPrice (f : Rows n → A) (k m : Nat) : Whole (Spike f k m) (price f k m 0) := by
  apply counted (fun v => region v.val)
  intro s
  by_cases h : Support f s
  · rw [weight,if_pos h,Nat.add_zero]
    apply enumerate ((paths s k).prod (labels f s m)) _
      (fun d => stamp h d.1 d.2) _ (stamp.present h)
    intro u v eq
    have same : make h u.1 (some u.2) = make h v.1 (some v.2) := congrArg Subtype.val eq
    exact Prod.ext (make.unique same).1 (Option.some.inj (make.unique same).2)
  rw [weight,if_neg h]
  refine ⟨[],List.nodup_nil,rfl,?_⟩
  intro v
  have ne : region v.val ≠ s := fun eq => h (eq ▸ (show Support f (region v.val) from v.val.support))
  simp [ne]

theorem canonical2 (pos : 0 < m) : Budget f k m 2 r true ↔ price f k m 1 ≤ r := by
  exact plainCost pos (priced _ _ _)

theorem canonical (pos : 0 < m) (tall : 3 ≤ t) : Budget f k m t r true ↔ price f k m 0 ≤ r := by
  exact timedCost pos tall (timedPrice _ _ _)

end Pinwheel.Collective.Query
