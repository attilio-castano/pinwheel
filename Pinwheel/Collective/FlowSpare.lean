import Pinwheel.Collective.FlowFourRoles
import Pinwheel.Collective.FlowConditional

/-! An absent auxiliary role, restored for reuse. Reduce a gate on any
population size to a finite test on the three roles plus bystanders. -/
namespace Pinwheel.Collective.Flow.Spare

open Duplex Screen Copy Four

variable {ι : Type} [DecidableEq ι] {i j h : ι} {g : List ι} {x : Mask ι}

inductive Role where
  | target
  | control
  | spare

def names : List Role := [.target,.control,.spare]

def role (j i h k : ι) : Option Role :=
  if k = i then some .target else
  if k = j then some .control else
  if k = h then some .spare else none

def data (a b : Bool) : Mask Role
  | .target => a
  | .control => b
  | .spare => false

def test (w : List (Cmd (Option Role))) :=
  [false,true].all fun a => [false,true].all fun b =>
    passes names w (data a b) (data (a ^^ !b) b)

def gate (j i h : ι) (w : List (Cmd (Option Role))) := w.map (Four.rename (role j i h))

structure Distinct (j i h : ι) : Prop where
  control : j ≠ i
  spare : h ≠ i
  other : h ≠ j

theorem covered : Covers names := by
  intro a
  cases a <;> simp [names]

theorem represented (c : Covers g) (d : Distinct j i h) : Copy.covers g (role j i h) := by
  intro a
  cases a
  · exact ⟨i,c i,by simp [role]⟩
  · exact ⟨j,c j,by simp [role,d.control]⟩
  exact ⟨h,c h,by simp [role,d.spare,d.other]⟩

theorem input (q : x h = false) : agrees (role j i h) x (data (x i) (x j)) := by
  intro k a r
  unfold role at r
  cases a <;> simp [data] <;> grind

theorem output (q : x h = false) :
    agrees (role j i h) (controlled j i x) (data (x i ^^ !x j) (x j)) := by
  intro k a r
  unfold role at r
  by_cases k₁ : k = i
  · subst k
    simp at r
    subst a
    simp [controlled,data,solo]
  simp [k₁] at r
  split at r <;> cases a <;> simp [controlled,data,solo,show (k == i) = false by simp [k₁]] <;> grind

theorem outside (k : ι) (e : role j i h k = none) : controlled j i x k = x k := by
  have a : k ≠ i := by intro t; simp [role,t] at e
  simp [controlled,solo,show (k == i) = false by simp [a]]

theorem all_sizes {w : List (Cmd (Option Role))} (c : Covers g) (d : Distinct j i h)
    (q : x h = false) (e : test w = true) :
    Moves g (enroll x) (tape (gate j i h w)) (enroll (controlled j i x)) := by
  have m (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have a := List.all_eq_true.mp (List.all_eq_true.mp e _ (m (x i))) _ (m (x j))
  exact populations covered c (represented c d) (input q) (output q) outside a

end Pinwheel.Collective.Flow.Spare
