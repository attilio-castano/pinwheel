import Pinwheel.Collective.FlowOpening

/-! A serial vote on each required site is an AND on group permission.
On the full roster it preserves either value of an incoming flag. -/
namespace Pinwheel.Collective.Flow.Core

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι}
  {s : Pool ι} {x y a d : Mask ι} {b r : Bool}

def query (a : Mask ι) := B false a everybody

def checkOne [DecidableEq ι] (i : ι) := [query (solo i),invert ι]

def requireEach [DecidableEq ι] (g : List ι) (y : Mask ι) :=
  (g.filter y).flatMap checkOne

def letIn [DecidableEq ι] (g : List ι) (y : Mask ι) :=
  [query (opposite y)] ++ requireEach g y

theorem ask : run g (flag x b) [query a] = flag x (!(b && seen g x a)) := by
  rw [one]
  change step g (testOp (test a everybody)).emit (flag x b) = _
  rw [same]
  exact forward_flag

variable [DecidableEq ι] {js : List ι}

theorem check (c : Covers g) : run g (flag x b) (checkOne i) = flag x (b && x i) := by
  rw [show checkOne i = [query (solo i)] ++ [invert ι] by rfl,thenDo,ask,flip c,solo_seen c]
  simp

theorem every (c : Covers g) :
    run g (flag x b) (js.flatMap checkOne) = flag x (b && js.all x) := by
  induction js generalizing b
  · simp [run,finish,Flow.run]
  rename_i j js ih
  rw [List.flatMap_cons,thenDo,check c,ih,List.all_cons,Bool.and_assoc]

theorem require_size : (requireEach g y).length = (g.filter y).length*2 := by
  simp [requireEach,List.length_flatMap,checkOne,List.map_const',List.sum_replicate_nat]

theorem open_target (c : Covers g) : run g (flag x true) (letIn g y) = flag x (matchesSet g y x) := by
  rw [letIn,thenDo,ask,requireEach,every c]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [matches_iff c,seen_iff,opposite,c _,←Bool.not_eq_true,funext_iff]
  grind

theorem open_full (c : Covers g) : run g (flag everybody false) (letIn g y) = enroll everybody := by
  rw [letIn,thenDo,ask,requireEach,every c]
  simp [everybody,flag]

end Pinwheel.Collective.Flow.Core
