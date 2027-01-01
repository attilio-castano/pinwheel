import Pinwheel.Collective.ListenCompiler

/-! Sorted rows of a direct listener and the two extreme slices. -/
namespace Pinwheel.Collective.Valuation

open Assignment (Plan score evaluate)
variable {α : Type} {xs ys zs : List Nat} {bs cs : List Bool} {ms : List (List Bool)}
  {d k n x y a b i j : Nat}

def Shape (k d : Nat) (xs : List Nat) := xs.length = k ∧ Plan d xs

def low (xs ys : List Nat) := xs.zipWith min ys

def high (xs ys : List Nat) := xs.zipWith max ys

def flat (n k : Nat) := List.replicate k n

def axis (i j d x : Nat) := flat 1 i ++ x :: flat d j

def Panel (k d : Nat) (ms : List (List Bool)) :=
  ms.length = k ∧ ∀ bs ∈ ms, bs.length = d

theorem flatShape (p : 1 ≤ x) (q : x ≤ d) : Shape k d (flat x k) := by
  simp [Shape,Plan,Assignment.Ordered,flat]
  exact fun _ => ⟨p,q⟩

theorem Shape.tail (h : Shape (k+1) d (x::xs)) : Shape k d xs := by
  exact ⟨Nat.succ.inj h.1,h.2.1.tail,fun y m => h.2.2 y (List.mem_cons_of_mem _ m)⟩

theorem Shape.head (h : Shape (k+1) d (x::xs)) : 1 ≤ x ∧ x ≤ d := by
  exact h.2.2 x List.mem_cons_self

theorem Shape.beginWith (p : 1 ≤ d) (h : Shape k d xs) : Shape (k+1) d (1::xs) := by
  refine ⟨congrArg Nat.succ h.1,List.pairwise_cons.mpr ⟨?_,h.2.1⟩,?_⟩
  · exact fun y m => (h.2.2 y m).1
  · intro y m
    rcases List.mem_cons.mp m with rfl|a
    · exact ⟨Nat.le_refl _,p⟩
    · exact h.2.2 y a

theorem Shape.lastRows (h : Shape k d xs) :
    low xs (flat d k) = xs ∧ high xs (flat d k) = flat d k := by
  induction k generalizing xs
  · have e := List.eq_nil_of_length_eq_zero h.1
    subst xs
    exact ⟨rfl,rfl⟩
  rename_i k ih
  cases xs
  · exact (Nat.succ_ne_zero k h.1.symm).elim
  rename_i x xs
  obtain ⟨s,t⟩ := ih h.tail
  simp only [low,high,flat] at s t ⊢
  rw [List.replicate_succ,List.zipWith_cons_cons,List.zipWith_cons_cons,
    Nat.min_eq_left h.head.2,Nat.max_eq_right h.head.2,s,t]
  exact ⟨rfl,rfl⟩

theorem Shape.corner (h : Shape (k+1) d (x::xs)) :
    low (x::xs) (1::flat d k) = 1::xs ∧ high (x::xs) (1::flat d k) = x::flat d k := by
  obtain ⟨s,t⟩ := h.tail.lastRows
  simp only [low,high] at s t ⊢
  rw [List.zipWith_cons_cons,List.zipWith_cons_cons,Nat.min_eq_right h.head.1,
    Nat.max_eq_left h.head.1,s,t]
  exact ⟨rfl,rfl⟩

end Pinwheel.Collective.Valuation
