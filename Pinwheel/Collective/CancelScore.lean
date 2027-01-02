import Pinwheel.Collective.CancelWorst

/-! Each entry counts the possible third members against whom this pair cancels first. Names of those members are omitted. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

def picks (w : List (Action ι)) (x y z : ι) :=
  decide (x ≠ z ∧ y ≠ z ∧ time w x y < time w x z ∧ time w x y < time w y z)

def score (w : List (Action ι)) (xs : List ι) (x y : ι) := xs.countP (picks w x y)

def covers (w v : List (Action ι)) (xs : List ι) :=
  ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → score w xs x y ≤ score v xs x y

theorem marked (w : List (Action ι)) (x y z : ι) :
    picks w x y z = true ↔ x ≠ z ∧ y ≠ z ∧ first w x y z := by
  simp [picks,first]

theorem symmetry (w : List (Action ι)) (xs : List ι) (x y : ι) :
    score w xs x y = score w xs y x := by
  apply List.countP_congr
  intro z _
  simp only [marked]
  exact ⟨fun ⟨l,r,e⟩ => ⟨r,l,e.flip⟩,fun ⟨r,l,e⟩ => ⟨l,r,e.flip⟩⟩

theorem fits (w : List (Action ι)) (a : x ∈ xs) (b : y ∈ xs) (d : x ≠ y) :
    score w xs x y + 2 ≤ xs.length := by
  have q := List.perm_cons_erase a
  have c := (List.mem_erase_of_ne d.symm).mpr b
  have r := q.trans ((List.perm_cons_erase c).cons x)
  unfold score
  rw [r.countP_eq (picks w x y),r.length_eq]
  simp [marked]
  exact List.countP_le_length

omit [DecidableEq ι] in
theorem recover {p q : ι → Bool} (le : xs.countP p ≤ xs.countP q)
    (back : ∀ i ∈ xs, q i = true → p i = true) :
    ∀ i ∈ xs, p i = true → q i = true := by
  classical
  intro i m a
  have f := (List.perm_cons_erase m)
  have h := List.countP_mono_left (l:=xs.erase i) (fun j b => back j (List.erase_subset b))
  rw [f.countP_eq p,f.countP_eq q,List.countP_cons,List.countP_cons,if_pos a] at le
  apply Classical.byContradiction
  intro b
  rw [if_neg b] at le
  omega

end Pinwheel.Collective.Cancel
