import Pinwheel.Collective.CheckpointClock

/-! Price a stored eligibility decision by converting rejection to an exact relay charge. -/
namespace Pinwheel.Collective.Checkpoint

open Standings (Field)
open Listen (hits bits basis)

variable {α : Type} {g : List α} {i j : α} {a h : Field α} {xs : List (Field α)}
  {v : Test} {vs : List Test} {bs cs : List Bool} {b : Bool} {n d : Nat}

def Universal (g : List α) (xs : List (Field α)) :=
  ∀ a : Field α, ∃ vs : List Test, vs.length = xs.length ∧
    ∀ i ∈ g, (row vs (bits xs i)).pass = a i

def probe : List Test → List Bool
  | [] => []
  | v::vs => v.stop :: (if v.stop then List.replicate vs.length false else probe vs)

theorem probeLength : (probe vs).length = vs.length := by
  induction vs
  · rfl
  rename_i v vs ih
  cases h : v.stop <;> simp [probe,h,ih]

theorem blank : hits xs bs (List.replicate n false) i = 0 := by
  simp [hits,Assignment.score,List.take_replicate]

theorem priceFailure (l : vs.length = xs.length) :
    hits xs (vs.map Test.test) (probe vs) i = (!(row vs (bits xs i)).pass).toNat := by
  induction vs generalizing xs
  · simp [hits,probe,Assignment.score,row]
  rename_i v vs ih
  cases xs
  · simp at l
  rename_i h xs
  have t := ih (xs:=xs) (Nat.succ.inj l)
  rw [List.map_cons,probe,Listen.hitStep,row,bits,List.map_cons]
  cases v.stop <;> cases u : (h i && v.test) <;>
    simp [u,enter,blank,t,bits]

theorem limit (a : g.Nodup) (b : 2 ≤ g.length) (free : Universal g xs) :
    g.length + 1 ≤ xs.length := by
  apply Listen.exactLimit a b
  intro h
  obtain ⟨vs,l,r⟩ := free fun j => !h j
  refine ⟨vs.map Test.test,probe vs,by simp [l],by rw [probeLength,l],?_⟩
  intro i m
  rw [priceFailure l,r i m,Bool.not_not]

end Pinwheel.Collective.Checkpoint
