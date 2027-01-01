import Pinwheel.Collective.CoincidenceBalance

/-! When A alone matters, let surviving providers add to both balances on B. -/
namespace Pinwheel.Collective.Coincidence

open Standings (Field Member)
open Duplex (Pair Offer Action play initial full empty next vote off offers States)
open Checkpoint (awake)
variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {a p c o : Field ι} {w : List (Action ι)}
variable {q : Poll ι} {qs : List (Poll ι)}
open Checkpoint (Dedicated speak yeses count)
variable {ps : List (Field ι)}

def borrow (c p : Field ι) : Poll ι :=
  ⟨fun i => if p i then .left else if c i then .right else .silent,⟨true,false⟩⟩

theorem onA : pass g a (borrow c p) = speak g a p := by
  simp [pass,Duplex.meets,borrow,both,bank,speak]
  apply congrArg (List.any g)
  funext i
  cases p i <;> cases c i <;> simp

theorem correct :
    active g a (ps.map (borrow c)) = count (yeses g a ps) := by
  induction ps
  · rfl
  rename_i p ps ih
  simp only [active,count,yeses,List.map_cons,List.countP_cons,onA,id_eq] at ih ⊢
  rw [ih]

theorem spends (h : c i = true) : uses (ps.map (borrow c)) i = ps.length := by
  induction ps
  · rfl
  rename_i p ps ih
  simp only [uses,List.map_cons,List.countP_cons,List.length_cons] at ih ⊢
  rw [ih]
  cases u : p i <;> simp [borrow,h,u]

theorem preservedAt (e : w ≠ []) (h : c i = true) :
    rank g (extend w (ps.map (borrow c))) i = rank g w i := by
  exact preserved e (by rw [spends h,List.length_map])

end Pinwheel.Collective.Coincidence
