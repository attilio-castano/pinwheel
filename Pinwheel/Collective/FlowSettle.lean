import Pinwheel.Collective.FlowChoose

/-! When a vote survives, it decides the discharge of old members. If
nobody is free, the missing members become the electorate. -/
namespace Pinwheel.Collective.Flow.Fallback

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι} {x s d l p k a : Mask ι}

def decideA (d k : Mask ι) := (Core.A false everybody (fun j => d j && !k j)).emit
def accept (d p : Mask ι) := commit [⟨d,opposite p⟩]
def settle (d p k : Mask ι) := decideA d k :: accept d p

def lose (x a d k : Mask ι) := fun i => x i && !(a i && d i && !k i)

theorem active_vote : any g (showAt x (opposite a)) everybody = seen g x a := by
  rw [called]
  apply Bool.eq_iff_iff.mpr
  simp [yes_iff,seen_iff,everybody,opposite]

theorem deciding : (answers g (decideA d k) (showAt x (opposite a))).left = seen g x a := by
  rw [←active_vote]
  exact early_vote (v:=⟨everybody,fun i => d i && !k i⟩) (pay:=false)

theorem present (e : seen g x a = true) : step g (decideA d k) (showAt x (opposite a)) =
    showAt (lose x a d k) (opposite a) := by
  funext j
  rw [step]
  have h := deciding (d:=d) (k:=k) (g:=g) (a:=a) (x:=x)
  rw [e] at h
  generalize answers g _ _ = v at *
  simp only [showAt,lose,opposite,decideA,Core.A,Core.Op.emit,issue]
  grind [advance]

theorem closing : finish g (showAt x l) (accept d p) =
    enroll (fun j => x j && (l j || p j || !yes g x l d)) := by
  rw [accept,commit_step]
  funext j
  change step _ _ (step _ _ _) _ = _
  rw [step_flush,change,called]
  simp only [showAt,enroll,nobody,opposite,effect,mark,free]
  grind

theorem absent (c : Covers g) (e : seen g x a = false) :
    step g (decideA d k) (showAt x (opposite a)) = showAt everybody x := by
  funext j
  have u : x j = true → a j = false := off c e
  rw [step]
  have h := deciding (d:=d) (k:=k) (g:=g) (a:=a) (x:=x)
  rw [e] at h
  generalize answers g _ _ = v at *
  simp only [showAt,opposite,decideA,Core.A,Core.Op.emit,issue,everybody]
  grind [advance]

theorem grant (c : Covers g) (ne : ∃ i, d i = true) (e : seen g x d = false) :
    finish g (showAt x (opposite d)) (settle d p k) = enroll (union x p) := by
  rw [settle,finish_cons,absent c e,closing]
  obtain ⟨j,m⟩ := ne
  have u : x j = false := Bool.eq_false_iff.mpr fun h => Bool.false_ne_true ((off c e h).symm.trans m)
  have v : yes g everybody x d = true := yes_iff.mpr ⟨j,c j,rfl,u,m⟩
  simp [v,everybody]
  rfl

theorem veto (z : Outside d s) (h : seen g x s = true) :
    finish g (showAt x (opposite s)) (settle d p k) = enroll x := by
  rw [settle,finish_cons,present h,closing]
  have q : lose x s d k = x := by funext j; have := z j; simp [lose]; grind
  rw [q]
  have v : yes g x (opposite s) d = false := by
    simp [←Bool.not_eq_true,yes_iff,opposite]
    grind [Outside]
  simp [v]

def discharge (x d p k : Mask ι) := fun i => x i && (!d i || (k i && p i))

theorem leave (c : Covers g) (h : seen g x d = true) :
    finish g (showAt x (opposite d)) (settle d p k) = enroll (discharge x d p k) := by
  rw [settle,finish_cons,present h,closing]
  congr 1
  funext j
  have v : lose x d d k j = true → d j = true → yes g (lose x d d k) (opposite d) d = true := by
    intro a b
    exact yes_iff.mpr ⟨j,c j,a,by simp [opposite,b],b⟩
  simp only [lose,opposite,discharge] at *
  grind

end Pinwheel.Collective.Flow.Fallback
