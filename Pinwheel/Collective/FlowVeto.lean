import Pinwheel.Collective.FlowPivot
import Pinwheel.Collective.FlowFlag

/-! The first question to the pivot also admits objections. A positive
answer from any objector sustains or starts the hold on the pivot. -/
namespace Pinwheel.Collective.Flow.Screen

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {x l a b p d u v : Mask ι}
  {t : Test ι} {w : List (Test ι)} {as : List (Mask ι)} {z : Bool}

def merge (p a : Mask ι) : Mask ι := fun i => p i || a i

def checkWith (as : List (Mask ι)) (p d a : Mask ι) : List (Test ι) :=
  let conclusion := [test p everybody,test everybody d]
  match as with
  | [] => test a p :: conclusion
  | s :: rest => test s p :: (checks rest ++ test (merge p a) p :: conclusion)

theorem joint (h : Outside p a) :
    yes g x (signal z p) (merge p a) = ((!z && seen g x p) || seen g x a) := by
  apply Bool.eq_iff_iff.mpr
  cases z <;> simp [yes_iff,seen_iff,signal,merge,nobody,and_or_left,exists_or]
  unfold Outside at h
  grind

theorem block (h : Outside p a) :
    act g x (signal z p) (test (merge p a) p) = signal ((!z && seen g x p) || seen g x a) p := by
  simp only [act,test,edit,joint h]
  funext i
  by_cases b : ((!z && seen g x p) || seen g x a) = true <;>
    simp [signal,b] <;> cases z <;> simp [nobody]

theorem echo {k : Bool} : act g x (signal k p) (test p everybody) =
    signal ((!k) && seen g x p) everybody := by
  simpa using forward (z:=!k) (g:=g) (x:=x) (a:=p) (d:=everybody) (u:=nobody)

theorem checks_length : (checkWith as p d a).length = as.length+3 := by
  cases as <;> simp [checkWith,checks]

theorem turns (e : seen g x everybody = true) (q : ApartFrom p as.tail) (h : Outside p a) :
    walk g x nobody (checkWith as p d a) = signal (!(as.all (seen g x) && seen g x p && !seen g x a)) d := by
  cases as
  · rw [checkWith,walk_cons,send_test,walk_cons,echo,walk_cons,invert e]
    simp [walk,Bool.and_comm]
  rename_i s r
  rw [checkWith,walk_cons,send_test,walk_append,streak (show ApartFrom p r from q),
    walk_cons,block h,walk_cons,echo,walk_cons,invert e]
  simp only [walk,List.foldl_nil,List.all_cons]
  cases seen g x p <;> cases seen g x a <;> simp

theorem show_flag : showAt x (signal (!z) everybody) = flag x z := by
  cases z <;> rfl

theorem veto (c : Covers g) (q : ApartFrom p as.tail) (h : Outside p a) :
    finish g (enroll x) ((checkWith as p everybody a).map Test.slot) =
      flag x (as.all (seen g x) && seen g x p && !seen g x a) := by
  rw [enroll,applied]
  by_cases e : seen g x everybody = true
  · rw [turns e q h,show_flag]
  rw [empty_flag c e]
  funext i
  have m : x i = false := Bool.eq_false_iff.mpr fun b => e (seen_iff.mpr ⟨i,c i,b,rfl⟩)
  simp [showAt,m,enroll]

end Pinwheel.Collective.Flow.Screen
