import Pinwheel.Collective.ListenDecision

/-! A relay cannot use the last test to change its own charge. Allow even a free decoder afterward. -/
namespace Pinwheel.Collective.Listen

open Assignment (level score Pulse filtered)
open Standings (Field)

variable {ι : Type} {g : List ι} {i j v : ι} {h a : Field ι}
  {xs ys : List (Field ι)} {bs cs ms : List Bool} {d k n m : Nat} {b : Bool}

def hits (xs : List (Field ι)) (ms cs : List Bool) (i : ι) :=
  score cs (whenAt xs ms i)

def Exact (g : List ι) (xs : List (Field ι)) :=
  ∀ a : Field ι, ∃ ms cs, ms.length = xs.length ∧ cs.length = xs.length ∧
    ∀ i ∈ g, hits xs ms cs i = (a i).toNat

def Arbitrary (g : List ι) (xs : List (Field ι)) :=
  ∀ a : Field ι, ∃ ms cs, ms.length = xs.length ∧ cs.length = xs.length ∧
    ∃ f : Nat → Bool, ∀ i ∈ g, f (hits xs ms cs i) = a i

theorem shorten (len : ms.length = xs.length) (p : xs ≠ []) :
    whenAt xs.dropLast ms.dropLast i = min xs.length (whenAt xs ms i) := by
  induction xs generalizing ms
  · contradiction
  rename_i h xs ih
  cases ms
  · simp at len
  rename_i b ms
  simp at len
  by_cases u : xs = []
  · subst xs
    simp at len
    subst ms
    rw [first]
    cases h i && b <;> rfl
  have v : ms ≠ [] := List.length_pos_iff.mp (len.symm ▸ List.length_pos_iff.mpr u)
  rw [List.dropLast_cons_of_ne_nil u,List.dropLast_cons_of_ne_nil v,first,first,List.length_cons]
  split
  · omega
  · rw [ih len u]
    omega

theorem trimmed (len : ms.length = xs.length) (size : cs.length = xs.length) (p : xs ≠ []) :
    hits xs ms cs i = score cs (whenAt xs.dropLast ms.dropLast i) := by
  rw [hits,shorten len p,←size]
  unfold score
  rw [Nat.min_comm,←List.take_take,List.take_length]

theorem totalLimit (h : Arbitrary g xs) (p : xs ≠ []) (d : g.Nodup) :
    g.length ≤ xs.length := by
  have free : Free g xs.dropLast := by
    intro a
    obtain ⟨ms,cs,len,size,f,u⟩ := h a
    refine ⟨ms.dropLast,by simp [len],fun n => f (score cs n),?_⟩
    intro i m
    dsimp only
    rw [←trimmed len size p,u i m]
  have q := capacity free d
  rw [List.length_dropLast] at q
  have l := List.length_pos_iff.mpr p
  omega

theorem hitStep {c : Bool} :
    hits (h::xs) (b::ms) (c::cs) i = c.toNat + if h i && b then 0 else hits xs ms cs i := by
  rw [hits,first]
  split
  · cases c <;> simp [score]
  · rw [score,List.take_succ_cons,List.countP_cons]
    cases c <;> simp [hits,score] <;> omega

end Pinwheel.Collective.Listen
