import Pinwheel.Collective.FlowExchange

/-! Move the source to the full roster, edit that row, then undo the move. -/
namespace Pinwheel.Collective.Flow.Core

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι}
  {s : Pool ι} {x y a d : Mask ι} {b r : Bool}

variable [DecidableEq ι] [DecidableEq (Mask ι)]

def lower (g : List ι) (y : Mask ι) :=
  (isolate g everybody).map testOp ++ close (opposite y)

def center (g : List ι) (y : Mask ι) (b : Bool) :=
  if b then lower g y else star g y

def code (g : List ι) (e : InPlace.Edit (Mask ι)) :=
  star g e.a ++ center g (InPlace.swap everybody e.a e.b) e.merge ++ star g e.a

theorem lower_spec (c : Covers g) (n : g.Nodup) :
    run g (enroll x) (lower g y) = enroll (if x = everybody then y else x) := by
  rw [lower,thenDo,tests,exact_set c n]
  split
  · rename_i e
    rw [(matches_iff c).mpr e,e]
    simp [flag,enroll,retire c,nobody,everybody,opposite]
  rename_i e
  rw [Bool.eq_false_iff.mpr (mt (matches_iff c).mp e)]
  simp [flag,blocked,retire c,everybody]

theorem center_spec (c : Covers g) (n : g.Nodup) :
    run g (enroll x) (center g y b) = enroll (InPlace.edit x ⟨everybody,y,b⟩) := by
  cases b
  · exact exchange c n
  exact lower_spec c n

theorem conjugate {α : Type} [DecidableEq α] (x a y b : α) (m : Bool) :
    InPlace.swap a y (InPlace.edit (InPlace.swap a y x) ⟨a,InPlace.swap a y b,m⟩) =
    InPlace.edit x ⟨y,b,m⟩ := by
  simp only [InPlace.edit,InPlace.swap]
  grind

theorem execute (c : Covers g) (n : g.Nodup) (e : InPlace.Edit (Mask ι)) :
    run g (enroll x) (code g e) = enroll (InPlace.edit x e) := by
  rw [code,thenDo,thenDo,exchange c n,center_spec c n,exchange c n,conjugate]

omit [DecidableEq (Mask ι)] in
theorem lower_cost : (lower g y).length ≤ g.length + 4 := by
  have h := isolate_cost (g:=g) (k:=everybody)
  have l := List.length_filter_le everybody g
  simp [lower,close]
  omega

theorem center_cost : (center g y b).length ≤ 4*g.length + 16 := by
  cases b
  · exact star_cost
  have h := lower_cost (g:=g) (y:=y)
  rw [center,if_pos rfl]
  omega

theorem edit_cost (e : InPlace.Edit (Mask ι)) : (code g e).length ≤ 12*g.length + 48 := by
  have u := star_cost (g:=g) (y:=e.a)
  have t := center_cost (g:=g) (y:=InPlace.swap everybody e.a e.b) (b:=e.merge)
  simp only [code,List.length_append]
  omega

end Pinwheel.Collective.Flow.Core
