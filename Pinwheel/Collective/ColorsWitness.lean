import Pinwheel.Collective.ColorsBase

/-! If a whole supply changes the baseline, some sublist of length at
most two already changes it. No assumptions about the number of owners. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
variable {is js : List (Fin n)}

def offer (is : List (Fin n)) : SetOf n := fun i => is.contains i

def SmallTests (is : List (Fin n)) (w : Word n) (k : Nat) :=
  ∀ js, js ⊆ is → js.length ≤ 2 → Stable k w (offer js)

theorem dropThree (a b c : Fin n) (is : List (Fin n)) :
    Together (offer (b::c::is)) (offer (a::c::is))
      (offer (a::b::is)) (offer (a::b::c::is)) := by
  constructor <;> funext h <;> simp [unite,offer] <;> grind

theorem SmallTests.down (p : SmallTests is w k) (lt : js ⊆ is) : SmallTests js w k := by
  exact fun _ sub le => p _ (List.Subset.trans sub lt) le

theorem SmallTests.all (hk : 3 ≤ k) (p : SmallTests is w k) : Stable k w (offer is) := by
  generalize h : is.length = m
  induction m using Nat.strongRecOn generalizing is
  rename_i m ih
  by_cases small : is.length ≤ 2
  · exact p _ (List.Subset.refl _) small
  obtain ⟨a,b,c,tail,rfl⟩ : ∃ a b c tail, is = a::b::c::tail := by
    cases is
    · simp at small
    rename_i a is
    cases is
    · simp at small
    rename_i b is
    cases is
    · simp at small
    exact ⟨_,_,_,_,rfl⟩
  simp only [List.length_cons] at h
  have smaller (ys : List (Fin n)) (le : ys.length < m) (sub : ys ⊆ a::b::c::tail) :=
    ih _ le (p.down sub) rfl
  apply (dropThree a b c tail).stable hk <;>
    apply smaller <;> first | (simp; omega) | (intro i hi; simp only [List.mem_cons] at hi ⊢; grind)

def Preserves (k : Nat) (w : Word n) (x : SetOf n) (is : List (Fin n)) :=
  Returns k (read w (unite x (offer is))) ∧
  turns k w (unite x (offer is)) = turns k w x

theorem smallTest (hk : 3 ≤ k) (check : ∀ js, js ⊆ is → js.length ≤ 2 → Preserves k w x js) :
    Preserves k w x is := by
  have same (js : List (Fin n)) : Preserves k w x js ↔ Stable k (shift w x) (offer js) := by
    simp [Preserves,Stable,turns]
  rw [same]
  apply SmallTests.all hk
  exact fun js sub size => (same js).mp (check js sub size)

theorem witness (hk : 3 ≤ k) (failure : ¬Preserves k w x is) :
    ∃ js, js ⊆ is ∧ js.length ≤ 2 ∧ ¬Preserves k w x js := by
  apply Classical.byContradiction
  intro no
  apply failure
  apply smallTest hk
  intro js sub le
  exact Classical.byContradiction (fun bad => no ⟨js,sub,le,bad⟩)

end Pinwheel.Collective.Colors
