import Pinwheel.Collective.FlowAdapter

/-! Carry the exact four timing classes until a word returns to a
direct register. B at 6 and B at 7 agree for every continuation. -/
namespace Pinwheel.Collective.Flow.Capture

open Duplex

variable {ι : Type} {p q r : States ι} {g : List ι} {u : Action ι}
  {v w : List (Action ι)}

def arrive (g : List ι) (p : States ι) (w : List (Action ι)) :=
  (play g p w).finish

def MovesAt (g : List ι) (p : States ι) (w : List (Action ι)) (q : States ι) :=
  synced (arrive g p w) q

theorem seq : arrive g p (v++w) = arrive g (arrive g p v) w := by
  rw [arrive,concat]
  rfl

theorem stable (h : synced p q) : synced (arrive g p w) (arrive g q w) := by
  induction w generalizing p q
  · exact h
  rename_i a w ih
  exact ih (h.step (g:=g) (a:=a))

theorem MovesAt.trans (a : MovesAt g p v q) (b : MovesAt g q w r) :
    MovesAt g p (v++w) r := by
  rw [MovesAt,seq]
  exact fun i => (stable (g:=g) (w:=w) a i).trans (b i)

theorem MovesAt.push (a : synced (next g u p) q) (b : MovesAt g q w r) :
    MovesAt g p (u::w) r := by
  exact (MovesAt.trans (v:=[u]) a b)

theorem finish {s y : Pool ι} (a : forget (arrive g p v) = s) (b : Moves g s w y) :
    forget (arrive g p (v++w)) = y := by
  obtain ⟨r,e,h⟩ := b
  rw [seq]
  exact (congrArg Report.finish (e _ a)).trans h

end Pinwheel.Collective.Flow.Capture
