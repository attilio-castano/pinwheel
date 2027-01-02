import Pinwheel.Collective.AlignmentLine

/-! A line of compatible waits computes the ordered matching optimum at every prefix. -/
namespace Pinwheel.Collective.Alignment

open Cycle

variable {B : Grid} {m n i j t k s : Nat} {b d a : Bool}

/-- A row-specific program is allowed. Interfaces match on every
use, including the two-clock sampler offset in the launch skew. -/
structure ArrayRun (w : Nat → Worker) (B : Grid) (ph : Nat → History)
    (top : Signal) (skew : Nat → Nat) : Prop where
  works : ∀ i, Implements (w i)
  initial : Correct (w 0) (B 0) (stream B 0) top
  first : Run (w 0) (B 0) top (ph 0)
  link : ∀ i, Fits (w i) (w (i+1)) (skew i)
  next : ∀ i, Run (w (i+1)) (B (i+1)) (line (w i) (ph i) (skew i)) (ph (i+1))

variable {w : Nat → Worker} {ph : Nat → History} {top : Signal} {skew : Nat → Nat}
variable (r : ArrayRun w B ph top skew)
include r

theorem ArrayRun.faithful (i) :
    Agrees (w i) (B i) (stream B i) (ph i) := by
  induction i
  · exact r.first.correct (r.works 0) r.initial
  rename_i i ih
  exact (r.next i).correct (r.works _) ((r.link i).connect ih _)

theorem ArrayRun.out {level} (tap : Reads (w i) t level) (early : t ≤ (w i).span) :
    (fun j => (w i).profile.releases (ph i j t) == level) = stream B (i+1) := by
  funext j; exact (r.faithful i).read tap early j

theorem ArrayRun.optimum {level} (tap : Reads (w i) t level)
    (early : t ≤ (w i).span) (n) :
    Best B (i+1) n (count (fun j => (w i).profile.releases (ph i j t) == level) n) := by
  rw [r.out tap early]; exact correct _ _ _

theorem ArrayRun.borderState (n i) :
    ph i n 0 = (w i).init (state (B i) (stream B i) n) := by
  exact r.faithful i n 0 (Nat.zero_le _)

theorem ArrayRun.borderRead (m n) :
    Best B m n (count (fun i => ph i n 0 == (w i).init false) m) := by
  suffices (fun i => ph i n 0 == (w i).init false) = border B n by
    rw [this]; exact finished _ _ _
  funext i; rw [r.borderState,border]
  have ne : (w i).init true ≠ (w i).init false := fun eq => Bool.noConfusion ((r.works i).states eq)
  cases state (B i) (stream B i) n <;> simp [ne]

end Pinwheel.Collective.Alignment
