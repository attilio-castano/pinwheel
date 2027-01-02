import Pinwheel.Collective.ColorsParity

/-! One subproblem has even width. Rounding the two subproblem
bounds separately recovers exactly 2^n−1 even with shared masks. -/
namespace Pinwheel.Collective.Colors

variable {n : Nat} {b : Bool} {x y : SetOf n} {w : Word n}

theorem decompose {w : Word (n+1)} {c : Nat} (h : Focus w c) :
    ∃ a b : Word n, w.length = a.length + b.length ∧ hits a empty = 0 ∧
      Focus a a.length ∧ Focus b (a.length+c) := by
  obtain ⟨a,b,len,e,eq⟩ := parts w
  have casesOf (x : SetOf n) :
      (hits a x + hits b x + c)%2 = 0 ∧
      (x = full → (a.length + hits b x + c)%2 = 1) ∧
      (x ≠ full → (a.length + hits b x + c)%2 = 0) := by
    have lo := (h (put false x)).2 (by simp [full_iff])
    have hi := h (put true x)
    simp only [ne_eq,full_iff,true_and,(eq x).1,(eq x).2] at lo hi
    exact ⟨lo,hi⟩
  refine ⟨a,b,len,e,?_,?_⟩
  · intro x
    obtain ⟨q,r,t⟩ := casesOf x
    constructor
    · intro s
      have := r s
      omega
    intro s
    have := t s
    omega
  intro x
  obtain ⟨q,r,t⟩ := casesOf x
  rw [show hits b x + (a.length+c) = a.length + hits b x + c by omega]
  exact ⟨r,t⟩

theorem power {c : Nat} (h : Focus w c) : 2^n ≤ w.length+1 := by
  induction n generalizing c
  · simp
  rename_i n ih
  obtain ⟨a,b,len,e,lo,hi⟩ := decompose h
  have small := ih lo
  have big := ih hi
  rw [len,Nat.pow_succ]
  cases n
  · have eq : (empty : SetOf 0) = full := funext fun i => Fin.elim0 i
    have := (lo empty).1 eq
    simp only [e,Nat.zero_add] at this
    simp only [Nat.pow_zero]
    omega
  rename_i n
  have ne : (empty : SetOf (n+1)) ≠ full := by
    intro eq
    have bad : false = true := congrFun eq 0
    contradiction
  have := (lo empty).2 ne
  rw [e,Nat.zero_add] at this
  rw [Nat.pow_succ] at small big ⊢
  omega

end Pinwheel.Collective.Colors
