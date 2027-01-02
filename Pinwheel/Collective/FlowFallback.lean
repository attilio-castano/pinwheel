import Pinwheel.Collective.FlowSettle

/-! A four-slot conditional roster change. The veto S comes first,
the fall back to P only happens when S and D are both vacant. -/
namespace Pinwheel.Collective.Flow.Fallback

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι} {x s d l p k a : Mask ι}

def rule (g : List ι) (s d p k x : Mask ι) :=
  if seen g x s then x else if seen g x d then discharge x d p k else union x p

def code (s d p k : Mask ι) := choose s d ++ settle d p k

def separate (s d p k : Mask ι) :=
  [Core.B true (union s d) (opposite (union s d)),Core.B true (opposite d) (opposite s),
   Core.A false everybody (fun j => d j && !k j),
   Core.A true d (opposite p),Core.B false nobody nobody]

theorem five {a' : Pool ι} : Core.run g a' (separate s d p k) = finish g a' (code s d p k) := by
  rw [code,settle,finish_append,finish_cons,accept,commit_step]
  rfl

theorem fits : (code s d p k).length = 4 ∧ (separate s d p k).length = 5 := by
  exact ⟨rfl,rfl⟩

theorem valid : Valid (code s d p k) := by
  rw [code,valid_append,choose,valid_cons,valid_cons,settle,valid_cons]
  exact ⟨⟨.inl rfl,.inl rfl,by simp [Valid]⟩,.inr (by simp [decideA,Core.Op.emit,Core.A,issue,everybody]),valid_commit⟩

theorem works (c : Covers g) (z : Outside d s) (ne : ∃ i, d i = true) :
    finish g (enroll x) (code s d p k) = enroll (rule g s d p k x) := by
  rw [code,finish_append,prepared c z,rule,active]
  split
  · exact veto z ‹_›
  split
  · exact leave c ‹_›
  exact grant c ne (Bool.eq_false_iff.mpr ‹_›)

theorem moves (c : Covers g) (z : Outside d s) (ne : ∃ i, d i = true) :
    Moves g (enroll x) (code s d p k) (enroll (rule g s d p k x)) := by
  exact ordered_move valid (works c z ne)

variable [DecidableEq ι] {j : ι}

def toggle (s : Mask ι) (i : ι) := code s (solo i) (solo i) nobody

def flip (g : List ι) (s : Mask ι) (i : ι) (x : Mask ι) : Mask ι :=
  fun j => x j ^^ (!seen g x s && solo i j)

theorem toggled (c : Covers g) (h : s i = false) :
    Moves g (enroll x) (toggle s i) (enroll (flip g s i x)) := by
  have z : Outside (solo i) s := by simp [Outside,solo]; grind
  have a : rule g s (solo i) (solo i) nobody x = flip g s i x := by
    funext v
    rw [rule,solo_seen c]
    by_cases t : v = i
    · subst v
      cases seen' : seen g x s <;> cases xi : x i <;>
        simp [flip,discharge,solo,nobody,union,seen',xi]
    cases seen' : seen g x s <;> cases x i <;>
      simp [flip,discharge,solo,nobody,union,seen',show (v == i) = false by simp [t]]
  rw [←a]
  exact moves c z ⟨i,by simp [solo]⟩

theorem four (c : Covers g) (h : j ≠ i) :
    (toggle (solo j) i).length = 4 ∧
    ∀ y, Moves g (enroll y) (toggle (solo j) i) (enroll (Four.controlled j i y)) := by
  refine ⟨rfl,fun y => ?_⟩
  have t := toggled (x:=y) c (s:=solo j) (i:=i) (by simp [solo,Ne.symm h])
  have e : flip g (solo j) i y = Four.controlled j i y := by
    funext v
    rw [flip,solo_seen c,Four.controlled]
  rwa [e] at t

end Pinwheel.Collective.Flow.Fallback
