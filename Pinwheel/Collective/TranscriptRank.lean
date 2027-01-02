import Pinwheel.Collective.Blackboard
import Pinwheel.Collective.Conversation

/-! A common answer costs the sum of two ranks. Each refined
transcript has rectangular support, even for a multi-way OR.
Fix one party's local input as the rows and vary the rest as columns.
The terminal answer may depend on private data on both sides. -/
namespace Pinwheel.Collective.Blackboard

open Conversation

variable {r w d : Nat} {α : Type} {u : Plan r α} {P : Input r α → Prop}

namespace Plan

abbrev Path := List Nat

def insert (i : Fin r) (a : α) (x : Input r α) :=
  replace x (fun _ => a) i

open Classical in
noncomputable def support (u : Plan r α) (i : Fin r) (p : Path) (a : α) :=
  decide (∃ x, u.code (insert i a x) = p)

variable {i : Fin r} {a : α} {p : Path} {x : Input r α}

theorem covered (present : u.code (insert i a x) = p) :
    u.support i p a := by
  simp [support]
  exact ⟨x, present⟩

theorem cross {b : α} (hit : u.code (insert i b x) = p) :
    u.support i p a ↔ u.code (insert i a x) = p := by
  refine ⟨?_, covered⟩
  simp only [support, decide_eq_true_eq]
  rintro ⟨y, other⟩
  have same := rectangle (hit.trans other.symm) i
  have eq : replace (insert i b x) (insert i a y) i = insert i a x := by
    funext j
    by_cases e : j = i <;> simp [insert, replace, e]
  exact eq ▸ same.trans hit

theorem columns (paths : List Path) (u : Plan r α) (i : Fin r) (x : Input r α) :
    Span (paths.map (u.support i))
      (fun a => decide (u.code (insert i a x) ∈ paths)) := by
  induction paths
  · simp only [List.not_mem_nil, decide_false]
    exact .zero
  rename_i p ps ih
  rw [List.map_cons]
  have tail := ih.enlarge (List.subset_cons_of_subset (u.support i p) (List.Subset.refl _))
  by_cases already : ∀ a, u.code (insert i a x) = p → p ∈ ps
  · suffices eq : ∀ a, u.code (insert i a x) ∈ p :: ps ↔ u.code (insert i a x) ∈ ps from
      by simpa only [eq] using tail
    intro a
    rw [List.mem_cons]
    grind
  obtain ⟨b, bad⟩ := Classical.not_forall.mp already
  have hit : u.code (insert i b x) = p ∧ p ∉ ps := by grind
  have layer : Span (u.support i p :: ps.map (u.support i)) (u.support i p) :=
    .row (List.mem_cons_self ..)
  suffices eq : (fun a => decide (u.code (insert i a x) ∈ p :: ps)) =
      add (u.support i p) (fun a => decide (u.code (insert i a x) ∈ ps)) from eq.symm ▸ .sum layer tail
  funext a
  have same := Bool.eq_iff_iff.mpr ((cross (a := a) hit.1).trans decide_eq_true_iff.symm)
  unfold add
  rw [same]
  by_cases h : u.code (insert i a x) = p <;> simp [h, hit.2]

open Classical in
noncomputable def label (u : Plan r α) (P : Input r α → Prop) (p : Path) :=
  decide (∃ x, u.code x = p ∧ P x)

noncomputable def rows (u : Plan r α) (P : Input r α → Prop) (i : Fin r) (b : Bool) :=
  (u.paths.filter (fun p => u.label P p == b)).map (u.support i)

theorem part (two : 2 ≤ r) (ok : u.Correct P) :
    u.label P (u.code x) ↔ P x := by
  simp only [label, decide_eq_true_eq]
  exact ⟨fun ⟨_, eq, yes⟩ => (ok.same two eq).mp yes, fun yes => ⟨x, rfl, yes⟩⟩

theorem budget (P : Input r α → Prop) (i : Fin r) (room : fits w u d) :
    (u.rows P i true).length + (u.rows P i false).length ≤ (w+1)^d := by
  have eq := (List.filter_append_perm (u.label P) u.paths).length_eq
  rw [List.length_append] at eq
  apply Nat.le_trans _ (limit room)
  simp [rows, eq]

theorem generates (two : 2 ≤ r) (ok : u.Correct P)
    (x : Input r α) (i : Fin r) (b : Bool) (out : α → Bool)
    (agrees : ∀ a, out a ↔ P (insert i a x)) :
    Span (u.rows P i b) (fun a => out a == b) := by
  unfold rows
  have lay := columns (u.paths.filter (fun p => u.label P p == b)) u i x
  refine Eq.mpr (congrArg (Span _) ?_) lay
  funext a
  have eq : out a = u.label P (u.code (insert i a x)) :=
    Bool.eq_iff_iff.mpr ((agrees a).trans (part two ok).symm)
  rw [Bool.eq_iff_iff]
  simp [listed, ← eq]

/-- A full upper triangular minor of size n for the predicate
requires at least 2n-1 refined paths. Adjoin the constant one to
the rejecting rows to span all the accepting columns as well. -/
theorem both {n : Nat} (two : 2 ≤ r) (ok : u.Correct P) (room : fits w u d)
    (i : Fin r) (row : Fin n → α) (col : Fin n → Input r α)
    (out : Fin n → α → Bool) (agrees : ∀ j a, out j a ↔ P (insert i a (col j)))
    (diagonal : ∀ j, out j (row j))
    (below : ∀ j k, out k (row j) → j.val ≤ k.val) :
    2*n ≤ (w+1)^d + 1 := by
  have yes (j) : Span (u.rows P i true) (out j) := by
    simpa using generates two ok (col j) i true (out j) (agrees j)
  have no (j) : Span ((fun _ => true) :: u.rows P i false) (out j) := by
    have inv := generates two ok (col j) i false (out j) (agrees j)
    have ext := inv.enlarge (List.subset_cons_of_subset (fun _ => true) (List.Subset.refl _))
    have one : Span ((fun _ => true) :: u.rows P i false) (fun _ => true) :=
      .row (List.mem_cons_self ..)
    refine Eq.mpr (congrArg (Span _) ?_) (one.sum ext)
    funext a
    simp [add]
  have y := Span.triangular row out yes diagonal below
  have n₀ := Span.triangular row out no diagonal below
  rw [List.length_cons] at n₀
  have := budget P i room
  omega

end Plan
end Pinwheel.Collective.Blackboard
