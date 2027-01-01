import Pinwheel.Collective.CheckpointDecision

/-! A two-row literal question previously impossible even as direct parity. -/
namespace Pinwheel.Collective.Checkpoint

open Valuation (Shape parity Computes)

def target (xs : List Nat) := decide (xs = [1,3])

def rules : List (Rule Nat) :=
  [⟨fun x => x == 1,false⟩, ⟨fun y => y != 3,true⟩]

theorem obstruction : ¬Computes parity 2 3 target := by
  intro h
  have x : Shape 2 3 [1,3] := by simp [Shape,Assignment.Plan,Assignment.Ordered]
  have y : Shape 2 3 [2,2] := by simp [Shape,Assignment.Plan,Assignment.Ordered]
  have a := h.modular _ _ x y
  exact Bool.noConfusion a

theorem corner {x y : Nat} {z : Nat → Bool} (a : x ∈ [1,2,3]) (b : y ∈ [1,2,3]) :
    (readAll (rules.map (applyRule [1,2,3] z)) [x,y]).paid = (target [x,y]).toNat := by
  have e : [x,y] ⊆ [1,2,3] := by simp [a,b]
  rw [(decision e).2]
  simp [rules,decideAt,target]

theorem assignIDs {x y : Nat} (a : x ∈ [1,2,3]) (b : y ∈ [1,2,3]) :
    let u := applyRule [1,2,3] (fun _ => true) ⟨fun v => v == 1,false⟩ x
    let v := applyRule [1,2,3] (fun _ => false) ⟨fun w => !decide (w = 3),true⟩ y
    (link u v).paid = (target [x,y]).toNat := by
  obtain ⟨p,q⟩ := choice (p:=⟨fun v => v == 1,false⟩) (z:=fun _ => true) a
  have s := (choice (p:=⟨fun w => !decide (w = 3),true⟩) (z:=fun _ => false) b).2
  simp [link,p,q,s,target]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [q]
    simp [h]

end Pinwheel.Collective.Checkpoint
