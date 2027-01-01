import Pinwheel.Collective.FlowHubPlan
import Pinwheel.Collective.FlowDuoBook

/-! Walk the hub plan directly, without undoing the change of pivot
between rows. The same proof works for both alphabets. -/
namespace Pinwheel.Collective.Flow.Row

open Colors Screen Duplex

variable {n p : Nat} {C : Type} {book : Row.Library (Fin n) C} {issue : C → Action (Fin n)}
  {f : SetOf n → SetOf n} {x : SetOf n} {w : List (Hub.Step (SetOf n))}

local instance streamEq : DecidableEq (SetOf n) := InPlace.equal

def Library.block (a : Library (Fin n) C) (s : Hub.Step (SetOf n)) :=
  a.center (List.finRange n) s.to s.merge

def Library.stream (a : Library (Fin n) C) (f : SetOf n → SetOf n) :=
  (Hub.plan nobody (rows n) f).flatMap a.block

theorem Correct.stream (h : Correct book (List.finRange n) issue) :
    Moves (List.finRange n) (enroll x) ((book.stream f).map issue) (enroll (f x)) := by
  rw [Library.stream,List.map_flatMap]
  have j : (Hub.plan nobody (rows n) f).foldl (Hub.act nobody) x = f x :=
    Hub.exact_plan (Four.distinct n) enumerate
  rw [←j]
  apply Moves.fold (step:=Hub.act nobody)
  intro s _ z
  exact ordered_move (h.valid _) (h.center List.mem_finRange)

theorem Bounded.blocks (h : Bounded book p) :
    (w.flatMap book.block).length ≤ p*w.length := by
  induction w
  · simp
  rename_i s w ih
  have t := h.center (g:=List.finRange n) (y:=s.to) (m:=s.merge)
  rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Library.block]
  omega

theorem Bounded.stream (h : Bounded book p) :
    ((book.stream f).map issue).length ≤ 2*p*2^n := by
  rw [List.length_map,Library.stream,←Colors.size n]
  apply Nat.le_trans h.blocks
  rw [Nat.mul_comm 2 p,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Hub.steps (enumerate nobody))

end Pinwheel.Collective.Flow.Row
