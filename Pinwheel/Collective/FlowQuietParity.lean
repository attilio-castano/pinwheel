import Std

/-! One bit can distinguish any two different vacancy functions.
The tests may be repeated with all requests after a cut turned off.
This statement is about functions, not the outputs of a single run. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Prefix

variable {α β : Type} {n i : Nat} {trim : α → Nat → α} {f g : α → Nat} {c : Nat → β}

def Truncates (n : Nat) (trim : α → Nat → α) (f : α → Nat) :=
  ∀ x, f x ≤ n ∧ ∀ k, f (trim x k) = min (f x) k

def Separates (n : Nat) (c : Nat → β) := ∀ i < n, c i ≠ c (i+1)

def parity (i : Nat) := i%2 == 1

theorem alternate : Separates n parity := by
  intro j _
  intro eq
  have h := Bool.eq_iff_iff.mp eq
  simp only [parity,beq_iff_eq] at h
  omega

theorem threshold (p : Truncates n trim f) (s : Separates n c) (x : α) :
    c (f (trim x i)) ≠ c (f (trim x (i+1))) ↔ i < f x := by
  obtain ⟨bound,cut⟩ := p x
  rw [cut,cut]
  by_cases gt : i < f x
  · rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    exact iff_of_true (s i (by omega)) gt
  rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
  exact iff_of_false (by simp) gt

theorem full (p : Truncates n trim f) (q : Truncates n trim g)
    (s : Separates n c) : (∀ x, c (f x) = c (g x)) ↔ f = g := by
  refine ⟨fun h => ?_,fun eq x => by rw [eq]⟩
  funext x
  have test (j : Nat) : j < f x ↔ j < g x := by
    rw [← threshold p s,← threshold q s,h,h]
  have a := test (f x)
  have b := test (g x)
  omega

theorem bounded (b : i ≤ n) : Truncates n min (min i) := by
  intro x
  exact ⟨by omega,by intro; omega⟩

theorem necessary (equal : c i = c (i+1)) (b : i < n) :
    ∃ p q, Truncates n min p ∧ Truncates n min q ∧ (∀ j, c (p j) = c (q j)) ∧ p ≠ q := by
  refine ⟨min i,min (i+1),bounded (by omega),bounded b,?_,?_⟩
  · intro j
    by_cases v : j ≤ i
    · rw [Nat.min_eq_right v,Nat.min_eq_right (by omega)]
    rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega),equal]
  intro same
  have bad : min i (i+1) = min (i+1) (i+1) := congrFun same (i+1)
  omega

/-- With a fixed, non-adaptive list of prefix cuts, every positive
length through n is indispensable in the worst case. -/
theorem indispensable (j : Nat) (lo : 0 < j) (hi : j ≤ n) :
    ∃ x y, x ≤ n ∧ y ≤ n ∧ x ≠ y ∧
      ∀ k ≤ n, k ≠ j → parity (min x k) = parity (min y k) := by
  refine ⟨j-1,min (j+1) n,by omega,by omega,by omega,?_⟩
  intro k a b
  apply Bool.eq_iff_iff.mpr
  simp only [parity,beq_iff_eq]
  omega

end Prefix

end Pinwheel.Collective.Flow.Quiet
