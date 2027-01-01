import Pinwheel.Collective.RectangleSerial

/-! For an even number of labels the XOR of all inequality columns is constant one. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {g : List Label} {r : Box} {i j : Nat}

open Conversation (Span)

def diagonal (l : List Box) (g : List Label) (y : Label) :=
  Conversation.add (combine l g) (col l y)

def identityBox (x : Label) : Box := ⟨fun z => z == x,fun y => decide (x ≠ y)⟩

def separate (g : List Label) := g.map identityBox

theorem identity (p : XOR g l) (u : g.Nodup) (e : g.length%2 = 0) (a : x ∈ g) (b : y ∈ g) :
    diagonal l g y x = true ↔ x = y := by
  unfold diagonal Conversation.add col
  rw [allColumns p a u e,p _ a _ b]
  simp

theorem xorLower (p : XOR g l) (u : g.Nodup) (e : g.length%2 = 0) :
    g.length ≤ l.length := by
  have v {x y : Label} (a : x ∈ g) (b : y ∈ g) := identity p u e a b
  suffices g.length ≤ (family l).length by simpa [family]
  apply Conversation.Span.triangular (fs:=family l) g.get (fun i => diagonal l g (g.get i))
  · exact fun _ => Span.sum columns generated
  · exact fun i => (v (List.get_mem _ i) (List.get_mem _ i)).mpr rfl
  · intro i j a
    have b := (v (List.get_mem _ i) (List.get_mem _ j)).mp a
    have y := congrArg (g.idxOf ·) b
    simp only [List.get_eq_getElem,u.idxOf_getElem] at y
    exact Nat.le_of_eq y

theorem evaluates (u : g.Nodup) :
    col (separate g) y x = if x ∈ g then decide (x ≠ y) else false := by
  induction g
  · simp [col,separate,read,serial]
  rename_i z g ih
  obtain ⟨h,a⟩ := List.nodup_cons.mp u
  change col (identityBox z :: separate g) y x = _
  rw [colStep,Conversation.add,ih a]
  by_cases t : x = z
  · subst z
    simp [identityBox,h]
  · have w : (x == z) = false := Bool.eq_false_iff.mpr (fun b => t (eq_of_beq b))
    simp [identityBox,t,w]

theorem xorExact (u : g.Nodup) (e : g.length%2 = 0) :
    XOR g (separate g) ∧ (separate g).length = g.length ∧
    ∀ l, XOR g l → (separate g).length ≤ l.length := by
  refine ⟨?_,by simp [separate],?_⟩
  · intro x a y _
    exact (evaluates (x:=x) (y:=y) u).trans (if_pos a)
  · intro l p
    simpa [separate] using xorLower p u e

end Pinwheel.Collective.Rectangle
