import Pinwheel.Collective.FlowCrossed

/-! No late releases means that on a clean permutation, late holds
are never entered. Any nonidentity early step already merges two inputs. -/
namespace Pinwheel.Collective.Flow.Basis

open Duplex Screen

variable {u : Core.Op Bool} {w : List (Core.Op Bool)} {s z : Pool Bool}
  {i : Bool} {x : Mask Bool} {h : Hold}

def outputs (u : Core.Op Bool) (x : Mask Bool) := step sites u.emit (enroll x)

def pair (s : Pool Bool) := (s false,s true)

def faithful (u : Core.Op Bool) :=
  Four.panels.all fun a => Four.panels.all fun b =>
    pair (outputs u a) != pair (outputs u b) || (a false == b false && a true == b true)

def fixed (u : Core.Op Bool) :=
  Four.panels.all fun a => pair (outputs u a) == pair (enroll a)

def clean (s : Pool Bool) := s false != .late && s true != .late

def firstCheck :=
  sites.all fun l => sites.all fun k =>
  Four.panels.all fun a => Four.panels.all fun b =>
    let v : Core.Op Bool := ⟨l,k,a,b⟩
    !(faithful v && Four.panels.all fun x => clean (outputs v x)) || fixed v

theorem checked : firstCheck = true := by
  decide +kernel

theorem covered (b : Bool) : b ∈ sites := by
  cases b <;> simp [sites]

theorem checkOne : (faithful u && Four.panels.all (fun x => clean (outputs u x))) = true →
    fixed u = true := by
  rcases u with ⟨l,k,a,b⟩
  have z := List.all_eq_true.mp checked _ (covered l)
  have q := List.all_eq_true.mp (List.all_eq_true.mp z _ (covered k)) _ (Four.all_panels a)
  have r := List.all_eq_true.mp q _ (Four.all_panels b)
  simp only [Bool.or_eq_true,Bool.not_eq_true'] at r
  grind

theorem unchanged (a : Function.Injective (outputs u)) (p : ∀ y j, outputs u y j ≠ .late) :
    outputs u x = enroll x := by
  have f : faithful u = true := by
    simp only [faithful,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,Bool.and_eq_true,beq_iff_eq]
    intro v _ w _
    by_cases e : pair (outputs u v) = pair (outputs u w)
    · have q := a (show outputs u v = outputs u w by
        funext j
        cases j
        · exact congrArg Prod.fst e
        exact congrArg Prod.snd e)
      simp [q]
    exact .inl e
  have k : fixed u = true := checkOne (by simp [f,clean,p])
  have r := beq_iff_eq.mp (List.all_eq_true.mp k _ (Four.all_panels x))
  funext j
  cases j
  · exact congrArg Prod.fst r
  exact congrArg Prod.snd r

def finalPool (w : List (Core.Op Bool)) (x : Mask Bool) := Core.run sites (enroll x) w

def keepsLate (w : List (Core.Op Bool)) := ∀ u ∈ w, u.emit.keep.right = true

theorem lasting (k : keepsLate w) (e : s i = .late) : Core.run sites s w i = .late := by
  induction w generalizing s
  · exact e
  rename_i u w ih
  apply ih (s:=step sites u.emit s) (fun t m => k t (List.mem_cons_of_mem _ m))
  simp [step,e,advance,k _ List.mem_cons_self]

theorem static (k : keepsLate w) (a : Function.Injective (finalPool w))
    (p : ∀ y j, finalPool w y j ≠ .late) : finalPool w = enroll := by
  induction w
  · rfl
  rename_i u w ih
  have h : keepsLate w := fun t m => k t (List.mem_cons_of_mem _ m)
  have f : Function.Injective (outputs u) := by
    intro x y e
    exact a (congrArg (fun t => Core.run sites t w) e)
  have b (y : Mask Bool) (j : Bool) : outputs u y j ≠ .late := fun e => p y j (lasting (w:=w) (s:=outputs u y) h e)
  have l : finalPool (u::w) = finalPool w := by
    funext y
    change Core.run sites (outputs u y) w = _
    rw [unchanged f b]
    rfl
  rw [l] at a p ⊢
  exact ih h a p

end Pinwheel.Collective.Flow.Basis
