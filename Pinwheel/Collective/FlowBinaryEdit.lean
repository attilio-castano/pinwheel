import Pinwheel.Collective.FlowBinaryBasis

/-! One contract for the two transformations around zero. The same
pivot and shift word are used for exchange and assignment. -/
namespace Pinwheel.Collective.Flow.Binary

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  {s u r : Pool ι} {w v : List (Bool × Mask ι)}
  [DecidableEq ι] {l : List ι}

def origin (g : List ι) (i : ι) (b : Bool) :=
  if b then assign g i else exchange g i

def center (g : List ι) (y : Mask ι) (b : Bool) :=
  match g.filter y with
  | [] => []
  | i::l => shift i l ++ origin g i b ++ shift i l

def price (n : Nat) (b : Bool) := if b then 30*n-21 else 34*n-28

theorem origin_ok [DecidableEq (Mask ι)] (c : Covers g) :
    Does g (enroll x) (origin g i b) (enroll (InPlace.edit x ⟨nobody,solo i,b⟩)) := by
  cases b
  · exact swap c
  exact merge c

theorem center_ok [DecidableEq (Mask ι)] (c : Covers g) (n : g.Nodup) :
    Does g (enroll x) (center g y b) (enroll (InPlace.edit x ⟨nobody,y,b⟩)) := by
  unfold center
  cases h : g.filter y
  · have e : y = nobody := funext fun j => Bool.eq_false_iff.mpr (List.filter_eq_nil_iff.mp h _ (c _))
    have t : InPlace.edit x ⟨nobody,y,b⟩ = x := by
      rw [e]
      unfold InPlace.edit InPlace.swap
      grind
    rw [t]
    exact Moves.nil
  rename_i i l
  have z := n.filter y
  rw [h] at z
  obtain ⟨p,q⟩ := List.nodup_cons.mp z
  have t := ((changed (x:=x) c q p).thenDo (origin_ok (i:=i) (b:=b) c)).thenDo (changed c q p)
  rw [transport (fun _ => back p),zero,destination c h p] at t
  exact t

theorem center_cost (c : Covers g) :
    (center g y b).length ≤ price g.length b := by
  unfold center
  cases h : g.filter y
  · exact Nat.zero_le _
  rename_i i l
  have e := List.length_filter_le y g
  rw [h,List.length_cons] at e
  obtain ⟨a,t⟩ := prices (i:=i) c
  rw [List.length_append,List.length_append,shifted]
  cases b <;> simp only [origin,price,if_true,Bool.false_eq_true,if_false] <;> omega

end Pinwheel.Collective.Flow.Binary
