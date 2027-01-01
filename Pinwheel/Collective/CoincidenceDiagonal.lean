import Pinwheel.Collective.CoincidenceWitness

/-! Two different witness cells can never be covered by the same column. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Eligible Spans All chunk)
open Layers (cube member)
variable {s d k n p m : Nat} {x y : Label} {ds : List Nat} {fs : List (Label → Bool)}
variable {i j : Token} {is : List Token}

def WitnessFor (n : Nat) (i : Token) (f : Label → Bool) :=
  f (word n i) = true ∧ ∀ x : Label, x.length = n → f x = true → queryBit i x = true

theorem notAll (h : valid n i) : ¬All n (queryBit i) := by
  intro b
  have k : i.atBit < n := by unfold valid at h; omega
  have a := first h (b (List.replicate n (!tag i)) List.length_replicate)
  rw [List.getElem?_replicate,if_pos k,Option.some.injEq] at a
  cases e : tag i <;> simp [e] at a

theorem incompatible (a : valid n i) (c : valid n j) (h : earlier i j)
    (x : queryBit j (word n i) = true) (y : queryBit i (word n j) = true) : False := by
  rcases h with ⟨u,v,t⟩|u
  · have r := asked (i:=i) (n:=n)
    rw [queryBit,beq_iff_eq,u,v] at r
    rw [queryBit,beq_iff_eq] at x
    exact t (r.symm.trans x)
  have z : i.atBit < j.atBit := by unfold valid at a; omega
  have p : j.atBit < n := by unfold valid at c; omega
  have b := first c x
  have d := first a y
  rw [beyond u p,Option.some.injEq] at b
  rw [before z,Option.some.injEq,←b] at d
  cases t : tag i <;> simp [t] at d

theorem support (h : valid n i) (q : Eligible n fs (queryBit i)) :
    ∃ f ∈ fs.dropLast, WitnessFor n i f := by
  rcases q.union with e|e
  · exact (notAll h e).elim
  obtain ⟨f,t,w,k⟩ := e _ (lengthWord h) asked
  exact ⟨f,t,w,k⟩

end Pinwheel.Collective.Coincidence
