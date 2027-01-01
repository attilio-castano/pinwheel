import Pinwheel.Collective.FlowDivert
import Pinwheel.Collective.FlowEliminate

/-! Generate every transposition with the full roster, without a helper. -/
namespace Pinwheel.Collective.Flow.Core

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι}
  {s : Pool ι} {x y a d : Mask ι} {b r : Bool}

variable [DecidableEq ι] [DecidableEq (Mask ι)]

def turn (g : List ι) (y : Mask ι) :=
  opening g ++ letIn g y ++ divert y

def rotate (y x : Mask ι) :=
  if x = everybody then y else
  if x = nobody then everybody else
  if x = y then nobody else x

def star (g : List ι) (y : Mask ι) :=
  if y = everybody then [] else
  if y = nobody then turn g nobody else turn g y ++ turn g nobody

theorem turn_spec (c : Covers g) (n : g.Nodup) (u : y ≠ everybody) :
    run g (enroll x) (turn g y) = enroll (rotate y x) := by
  rw [turn,thenDo,thenDo,open_all c n,rotate]
  by_cases e : x = everybody
  · subst x
    simp only [if_true,(matches_iff c).mpr (rfl : (everybody : Mask ι) = everybody),
      lifted,ite_self,Bool.not_true,open_full c,full_target c u]
  rw [if_neg e,Bool.eq_false_iff.mpr (mt (matches_iff c).mp e),Bool.not_false,open_target c]
  by_cases h : x = nobody
  · rw [if_pos h,lifted, (clear_iff c).mpr h]
    simp only [Bool.false_eq_true,if_false,Bool.eq_false_iff.mpr (mt (matches_iff c).mp (Ne.symm u))]
    simpa only [flag,Bool.false_eq_true,if_false] using save (x:=everybody) (y:=y) c
  have l : lifted g x = x := by simp [lifted,clear_iff c,h]
  rw [l,if_neg h]
  split
  · rename_i b
    rw [(matches_iff c).mpr b,b]
    exact empty_target (y:=y) c
  rename_i b
  rw [Bool.eq_false_iff.mpr (mt (matches_iff c).mp b)]
  exact save (x:=x) (y:=y) c

theorem exchange (c : Covers g) (n : g.Nodup) :
    run g (enroll x) (star g y) = enroll (InPlace.swap everybody y x) := by
  rw [star]
  by_cases u : y = everybody
  · rw [if_pos u]
    change enroll x = _
    unfold InPlace.swap
    grind
  have z : (nobody : Mask ι) ≠ everybody := by
    intro b
    apply u
    funext i
    have := congrFun b i
    simp [nobody,everybody] at this
  rw [if_neg u]
  split
  · rw [turn_spec c n z]
    unfold InPlace.swap rotate
    grind
  rw [thenDo,turn_spec c n u,turn_spec c n z]
  unfold InPlace.swap rotate
  grind

omit [DecidableEq (Mask ι)] in
theorem turn_cost : (turn g y).length ≤ g.length + 2*(g.filter y).length + 8 := by
  have h := open_size (g:=g)
  simp [turn,letIn,divert,close,require_size]
  omega

theorem star_cost : (star g y).length ≤ 4*g.length + 16 := by
  have h := turn_cost (g:=g) (y:=y)
  have l := List.length_filter_le y g
  have q := turn_cost (g:=g) (y:=nobody)
  have e : g.filter nobody = [] := by simp [List.filter_eq_nil_iff,nobody]
  rw [e,List.length_nil] at q
  unfold star
  split
  · simp
  split <;> simp <;> omega

end Pinwheel.Collective.Flow.Core
