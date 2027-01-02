import Pinwheel.Collective.FlowExhibit

/-! Lower bounds for the uniform family of witness programs. -/
namespace Pinwheel.Collective.Flow.Share

open Duplex Level

variable {ι X : Type} {fine : Bool}
    {u : X → Event ι} {s : Phase} {f c d : Pair}

def First (fine : Bool) (u : X → Event ι) := expose fun x => (u x).left fine
def Second (fine : Bool) (u : X → Event ι) := expose fun x => (u x).right fine

def AcceptsA (fine : Bool) (s : Phase) (f c d : Pair) (x : Level) :=
  effect fine s d x (signal f.right c.right) =
    effect fine s d (signal f.left c.left) (signal f.right c.right)

theorem need5 (a : f.left = false) (m : s ≠ .a5) (v : AcceptsA fine s f c d answer) :
    AcceptsA fine s f c d absent := by
  cases s <;> grind [AcceptsA,effect,project,update,signal,reduce]

theorem need4 (a : f.left = false) (b : f.right = false) (m : s ≠ .a4)
    (v : effect fine s d (signal f.left c.left) answer =
         effect fine s d (signal f.left c.left) (signal f.right c.right)) :
    AcceptsA fine s f c d renew := by
  cases s <;> grind [AcceptsA,effect,project,update,signal,reduce]

theorem needs_five (z : First fine u = held) : ∃ x i, (u x).before i = .a5 := by
  have y : (First fine u).allow answer := by simp [z,held,Code.port,Window.admits]
  have n : ¬(First fine u).allow absent := by simp [z,held,Code.port,Window.admits]
  apply Classical.byContradiction
  intro e
  apply n
  intro x h
  exact ⟨by simp,fun i => need5 (f:=(u x).votes) (c:=(u x).marks) h
    (fun f => e ⟨x,i,f⟩) ((y x h).2 i)⟩

theorem needs_four (z : First fine u = offOnly) (b : Second fine u = unit) :
    ∃ x i, (u x).before i = .a4 := by
  have y : (Second fine u).allow answer := by simp [b,unit]
  have t : ¬(Second fine u).may := by simp [b,unit]
  have n : ¬(First fine u).allow renew := by simp [z,offOnly,Code.port,Window.admits]
  apply Classical.byContradiction
  intro e
  apply n
  intro x h
  have r : (u x).votes.right = false := by
    cases q : (u x).votes.right
    · rfl
    exact False.elim (t ⟨x,q⟩)
  exact ⟨by simp,fun i => need4 (f:=(u x).votes) (c:=(u x).marks) h r
    (fun f => e ⟨x,i,f⟩) ((y x r).2 i)⟩

theorem two_inputs (a : (First fine u).may) (b : (First fine u).silent) :
    ∃ x y : X, x ≠ y := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,l⟩ := b
  exact ⟨x,y,by rintro rfl; rw [l] at h; contradiction⟩

theorem two_sites {g : List ι} {s : States ι} {d : Action ι} (a : vote g d s = full) :
    ∃ i j : ι, i ≠ j := by
  have x := congrArg Pair.left a
  have y := congrArg Pair.right a
  simp [vote,full] at x y
  obtain ⟨i,_,h⟩ := x
  obtain ⟨j,_,e⟩ := y
  exact ⟨i,j,by rintro rfl; grind⟩

end Pinwheel.Collective.Flow.Share
