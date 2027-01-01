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

abbrev Base (ι : Type) := ι → Bool → List (Bool × Mask ι)

def route (op : Toggle ι) (base : Base ι) (g : List ι) (y : Mask ι) (b : Bool) :=
  match g.filter y with
  | [] => []
  | i::l => shift op i l ++ base i b ++ shift op i l

def center (g : List ι) := route control (origin g) g

def price (n : Nat) (b : Bool) := if b then 30*n-21 else 34*n-28

theorem origin_ok [DecidableEq (Mask ι)] (c : Covers g) :
    Does g (enroll x) (origin g i b) (enroll (InPlace.edit x ⟨nobody,solo i,b⟩)) := by
  cases b
  · exact swap c
  exact merge c

variable {op : Toggle ι} {base : Base ι} {p : Nat}

theorem route_ok [DecidableEq (Mask ι)] (c : Covers g) (n : g.Nodup) (a : Toggles g op)
    (d : ∀ i b x, Does g (enroll x) (base i b) (enroll (InPlace.edit x ⟨nobody,solo i,b⟩))) :
    Does g (enroll x) (route op base g y b) (enroll (InPlace.edit x ⟨nobody,y,b⟩)) := by
  unfold route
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
  have t := ((changed (x:=x) a q p).thenDo (d i b _)).thenDo (changed a q p)
  rw [transport (fun _ => back p),zero,destination c h p] at t
  exact t

omit [DecidableEq ι] in
theorem route_size {k : Nat} (a : ∀ i j, (op i j).length = p) (d : ∀ i, (base i b).length = k) :
    (route op base g y b).length =
      if (g.filter y).length = 0 then 0 else 2*p*((g.filter y).length-1)+k := by
  unfold route
  cases h : g.filter y
  · rfl
  simp [shifted a,d,Nat.add_mul,show 2*p = p+p by omega]
  omega

theorem center_ok [DecidableEq (Mask ι)] (c : Covers g) (n : g.Nodup) :
    Does g (enroll x) (center g y b) (enroll (InPlace.edit x ⟨nobody,y,b⟩)) := by
  exact route_ok (op:=control) (base:=origin g) c n (fun _ _ e _ => controlled_ok c e)
    (fun _ _ _ => origin_ok c)

theorem center_cost (c : Covers g) :
    (center g y b).length ≤ price g.length b := by
  have r (i : ι) : (origin g i b).length = if b then 4*g.length+5 else 8*g.length-2 := by
    obtain ⟨a,t⟩ := prices (i:=i) c
    cases b <;> simp [origin,a,t]
  rw [center,route_size (fun _ _ => control_size) r]
  have e := List.length_filter_le y g
  unfold price
  split <;> split <;> omega

end Pinwheel.Collective.Flow.Binary
