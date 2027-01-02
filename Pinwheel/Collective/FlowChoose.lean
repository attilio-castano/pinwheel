import Pinwheel.Collective.FlowShortSpare

/-! Two late votes select the members of S if any, otherwise the members
of D. Everybody else who was present waits on B. -/
namespace Pinwheel.Collective.Flow.Fallback

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι} {x s d l p k a : Mask ι}

def union (s d : Mask ι) : Mask ι := fun i => s i || d i

def late (a l : Mask ι) := issue true false ⟨a,l⟩

def choose (s d : Mask ι) :=
  [late (union s d) (opposite (union s d)),late (opposite d) (opposite s)]

def active (g : List ι) (x s d : Mask ι) :=
  if seen g x s then s else d

theorem called : any g (showAt x l) a = yes g x l a := by
  apply Bool.eq_iff_iff.mpr
  simp [any_iff,yes_iff,showAt]
  grind

theorem save : step g (late a p) (showAt x l) = showAt x (union l (signal (yes g x l a) p)) := by
  funext j
  rw [late,change,called]
  simp only [effect,free,showAt,union,mark,signal]
  cases yes g x l a <;> simp [nobody] <;> grind

theorem joint : seen g x (union s d) = (seen g x s || seen g x d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,seen_iff,union]
  grind

theorem second (e : Outside d s) :
    yes g x (opposite (union s d)) (opposite d) = seen g x s := by
  apply Bool.eq_iff_iff.mpr
  simp [yes_iff,seen_iff,opposite,union]
  unfold Outside at e
  grind

theorem off (c : Covers g) (e : seen g x a = false) (u : x i = true) : a i = false := by
  apply Bool.eq_false_iff.mpr
  intro t
  exact Bool.false_ne_true (e.symm.trans (seen_iff.mpr ⟨i,c i,u,t⟩))

theorem prepared (c : Covers g) (e : Outside d s) :
    finish g (enroll x) (choose s d) = showAt x (opposite (active g x s d)) := by
  change step g _ (step g _ (showAt x nobody)) = _
  rw [save,save,←seen,joint]
  have h (z : Mask ι) : union nobody z = z := by funext i; simp [union,nobody]
  rw [h]
  unfold active
  by_cases a : (seen g x s || seen g x d) = true
  · simp only [a,signal,if_true,second e]
    funext j
    cases u : seen g x s
    · by_cases v : x j = true
      · simp [showAt,opposite,union,off c u v,nobody]
      simp [showAt,v]
    simp [showAt,opposite,union]
    grind
  simp at a
  obtain ⟨u,t⟩ := a
  simp only [u,t,signal,Bool.false_or,Bool.false_eq_true,if_false,h]
  funext j
  by_cases v : x j = true
  · have b := off c t v
    have y : yes g x nobody (opposite d) = true :=
      yes_iff.mpr ⟨j,c j,v,rfl,by simp [opposite,b]⟩
    simp [showAt,y,opposite,b,off c u v]
  simp [showAt,v]

end Pinwheel.Collective.Flow.Fallback
