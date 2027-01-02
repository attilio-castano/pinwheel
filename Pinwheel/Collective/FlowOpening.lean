import Pinwheel.Collective.FlowCore

/-! One lapse of A brings the empty roster back. Remember the difference
between its result and the full roster in the other hold. -/
namespace Pinwheel.Collective.Flow.Core

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι}
  {s : Pool ι} {x y a d : Mask ι} {b r : Bool}

def breathe (ι : Type) := A (ι:=ι) false everybody nobody

def opening [DecidableEq ι] (g : List ι) :=
  (isolate g everybody).map testOp ++ [invert ι] ++ [breathe ι]

def lifted (g : List ι) (x : Mask ι) :=
  if seen g x everybody then x else everybody

theorem clear_iff (c : Covers g) : seen g x everybody = false ↔ x = nobody := by
  simp [funext_iff,seen_iff,←Bool.not_eq_true,c _,everybody,nobody]

theorem hear : (answers g (breathe ι).emit s).left = any g s everybody := by
  exact early_vote (v:=⟨everybody,nobody⟩) (pay:=false)

theorem wake : run g (enroll x) [breathe ι] = enroll (lifted g x) := by
  have h : (answers g (breathe ι).emit (enroll x)).left = seen g x everybody := by
    rw [hear]
    apply Bool.eq_iff_iff.mpr
    simp [any_iff,seen_iff,enroll,showAt,nobody]
  rw [one]
  funext i
  rw [step]
  generalize answers g (breathe ι).emit (enroll x) = p at *
  simp only [enroll,showAt,lifted,←h]
  by_cases v : p.left = true <;> by_cases b : x i = true <;>
    simp [v,b,nobody,everybody,advance,breathe,A,Op.emit,issue]

theorem asleep : run g (blocked everybody) [breathe ι] = blocked everybody := by
  rw [one]
  funext i
  simp [step,blocked,showAt,everybody,breathe,A,Op.emit,advance]

variable [DecidableEq ι]

theorem open_all (c : Covers g) (n : g.Nodup) :
    run g (enroll x) (opening g) = flag (lifted g x) (!matchesSet g everybody x) := by
  rw [opening,thenDo,thenDo,tests,exact_set c n,flip c]
  cases e : matchesSet g everybody x
  · exact wake
  have u := (matches_iff c).mp e
  subst x
  rw [show lifted g everybody = everybody by simp [lifted]]
  exact asleep

theorem open_size : (opening g).length ≤ g.length+4 := by
  have h := isolate_cost (g:=g) (k:=everybody)
  have q := List.length_filter_le everybody g
  simp only [opening,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

end Pinwheel.Collective.Flow.Core
