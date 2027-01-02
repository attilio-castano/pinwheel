import Pinwheel.Collective.FlowProgram

/-! A release following a quiet side can share the slot. Record the exact
change to the clock readings. Equal behavior can have unequal dates. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {u : Action ι} {p : States ι}
  {w v : List (Action ι)}
  {s : Pool ι} {c : Pair}

def allowed (u : Action ι) (c : Pair) :=
  (c.left = true ∨ ∀ i, u.offer i ≠ .left) ∧
  (c.right = true ∨ ∀ i, u.offer i ≠ .right)

def fuse (u : Action ι) (c : Pair) : Action ι :=
  { u with keep := ⟨u.keep.left && c.left, u.keep.right && c.right⟩ }

theorem quiet (g : List ι) (s : Pool ι) (c : Pair) : answers g (rest c) s = empty := by
  simp [answers,send,rest,empty]

theorem fused_legal (z : Legal u) (e : c.left = true ∨ ∀ i, u.offer i ≠ .right) :
    Legal (fuse u c) := by
  unfold Legal fuse at *
  dsimp only
  grind

theorem permitted (e : allowed u c) (g : List ι) (s : Pool ι) :
    ((answers g u s).left = true → c.left = true) ∧
    ((answers g u s).right = true → c.right = true) := by
  simp [answers,send]
  unfold allowed at e
  grind

theorem release_law {f : Pair} (a : f.left = true → c.left = true)
    (b : f.right = true → c.right = true) (k d : Pair) (x : Hold) :
    advance (advance x f k d) empty c empty =
    advance x f ⟨k.left && c.left,k.right && c.right⟩ d := by
  cases x <;> grind [advance,empty]

theorem fuse_step (e : allowed u c) : step g (rest c) (step g u s) = step g (fuse u c) s := by
  obtain ⟨a,b⟩ := permitted e g s
  funext i
  rw [step,quiet]
  exact release_law a b u.keep (u.drop i) (s i)

theorem price (e : allowed u c) (w : List (Action ι)) (g : List ι) (s : Pool ι) :
    let x := run g s (u :: rest c :: w)
    let y := run g s (fuse u c :: w)
    x.finish = y.finish ∧
    x.words = answers g u s :: empty :: y.words.tail ∧
    x.offers = y.offers ∧
    ∀ i, x.holds i = (!free (step g u s i)).toNat + y.holds i := by
  dsimp only
  rw [run,run,run,quiet,fuse_step e]
  have t (i : ι) : send (rest c) (step g u s) i = .silent := by simp [send,rest]
  simp [t]
  rfl

end Pinwheel.Collective.Flow
