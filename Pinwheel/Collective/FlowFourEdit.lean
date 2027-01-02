import Pinwheel.Collective.FlowFourTurn

/-! Keep the elimination algorithm and change only the implementation
of the elementary edits. -/
namespace Pinwheel.Collective.Flow.Four

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {s : Pool ι}
  {x y a d : Mask ι} {b : Bool}

variable [DecidableEq ι] [DecidableEq (Mask ι)]

def star (g : List ι) (y : Mask ι) :=
  if y = everybody then [] else
  if y = nobody then turn g nobody else turn g y ++ turn g nobody

def center (g : List ι) (y : Mask ι) (b : Bool) :=
  if y = everybody then [] else if b then to g y else star g y

def code (g : List ι) (e : InPlace.Edit (Mask ι)) :=
  star g e.a ++ center g (InPlace.swap everybody e.a e.b) e.merge ++ star g e.a

theorem exchange (c : Covers g) (n : g.Nodup) :
    run g (enroll x) (star g y) = enroll (InPlace.swap everybody y x) := by
  rw [←Core.exchange c n,star,Core.star]
  by_cases e : y = everybody
  · rw [if_pos e,if_pos e]; rfl
  have z : (nobody : Mask ι) ≠ everybody := by
    intro b
    apply e
    funext i
    have := congrFun b i
    simp [nobody,everybody] at this
  rw [if_neg e,if_neg e]
  split
  · rw [turn_spec c n z,Core.turn_spec c n z]
  rw [thenDo,Core.thenDo,turn_spec c n e,Core.turn_spec c n e,turn_spec c n z,Core.turn_spec c n z]

theorem center_spec (c : Covers g) (n : g.Nodup) :
    run g (enroll x) (center g y b) = enroll (InPlace.edit x ⟨everybody,y,b⟩) := by
  rw [center]
  split
  · change enroll x = _
    simp only [InPlace.edit,InPlace.swap]
    grind
  rename_i e
  cases b
  · exact exchange c n
  exact send_to c e

theorem execute (c : Covers g) (n : g.Nodup) (e : InPlace.Edit (Mask ι)) :
    run g (enroll x) (code g e) = enroll (InPlace.edit x e) := by
  rw [code,thenDo,thenDo,exchange c n,center_spec c n,exchange c n,Core.conjugate]

theorem star_cost : (star g y).length ≤ 6*g.length + 12 := by
  have e : g.filter nobody = [] := by simp [List.filter_eq_nil_iff,nobody]
  have l := List.length_filter_le y g
  unfold star
  split
  · simp
  split <;> simp [turn_size,e] <;> omega

theorem center_cost : (center g y b).length ≤ 6*g.length + 12 := by
  have u := star_cost (g:=g) (y:=y)
  have l := List.length_filter_le everybody g
  unfold center
  split
  · simp
  split
  · simp [to,all_size,send,commit]; omega
  exact u

theorem edit_cost (e : InPlace.Edit (Mask ι)) : (code g e).length ≤ 18*g.length + 36 := by
  have u := star_cost (g:=g) (y:=e.a)
  have t := center_cost (g:=g) (y:=InPlace.swap everybody e.a e.b) (b:=e.merge)
  simp only [code,List.length_append]
  omega

end Pinwheel.Collective.Flow.Four
