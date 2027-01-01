import Pinwheel.Collective.FlowRosterState

/-! Replacing exact-match by a longer list of single-mask questions
removes the last independently addressed listener. -/
namespace Pinwheel.Collective.Flow.Four

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {s : Pool ι}
  {x y a d : Mask ι} {b : Bool}

variable [DecidableEq ι]

def allOf (g : List ι) (y : Mask ι) : List (Cmd ι) :=
  (g.filter y).flatMap (fun i => [.question (solo i),.question everybody])

def condition (g : List ι) (y : Mask ι) : List (Cmd ι) :=
  [.question (opposite y)] ++ allOf g y

def turn (g : List ι) (y : Mask ι) : List (Cmd ι) :=
  (allOf g everybody ++ [.question everybody,.wake]) ++ condition g y ++ send y

def to (g : List ι) (y : Mask ι) := allOf g everybody ++ send y

theorem map_all : (allOf g y).map lower = Core.requireEach g y := by
  rw [allOf,List.map_flatMap]
  rfl

theorem admit : run g s (condition g y) = Core.run g s (Core.letIn g y) := by
  rw [run,condition,List.map_append,map_all]; rfl

theorem all_true (c : Covers g) :
    run g (enroll x) (allOf g everybody) = flag x (matchesSet g everybody x) := by
  rw [run,map_all,Core.requireEach,show enroll x = flag x true by rfl,Core.every c]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [matches_iff c,funext_iff,everybody,c _]

theorem first (c : Covers g) (n : g.Nodup) :
    run g (enroll x) (allOf g everybody ++ [.question everybody,.wake]) =
    Core.run g (enroll x) (Core.opening g) := by
  rw [thenDo,all_true c,Core.opening,Core.thenDo,Core.thenDo,Core.tests,exact_set c n]
  rfl

variable [DecidableEq (Mask ι)]

theorem send_to (c : Covers g) (u : y ≠ everybody) :
    run g (enroll x) (to g y) = enroll (if x = everybody then y else x) := by
  rw [to,thenDo,all_true c,sends]
  split
  · rename_i e
    rw [(matches_iff c).mpr e,e]
    exact Core.full_target c u
  rename_i e
  rw [Bool.eq_false_iff.mpr (mt (matches_iff c).mp e)]
  exact Core.save (x:=x) (y:=y) c

theorem turn_spec (c : Covers g) (n : g.Nodup) (u : y ≠ everybody) :
    run g (enroll x) (turn g y) = enroll (Core.rotate y x) := by
  rw [turn,thenDo,thenDo,first c n,admit,sends,←Core.thenDo,←Core.thenDo]
  rw [←List.append_assoc]
  exact Core.turn_spec c n u

omit [DecidableEq (Mask ι)] in
theorem all_size : (allOf g y).length = 2*(g.filter y).length := by
  simp [allOf,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

omit [DecidableEq (Mask ι)] in
theorem turn_size : (turn g y).length = 2*g.length + 2*(g.filter y).length + 6 := by
  have e : g.filter everybody = g := List.filter_eq_self.mpr (by simp [everybody])
  simp [turn,condition,all_size,e,send,commit]
  omega

end Pinwheel.Collective.Flow.Four
