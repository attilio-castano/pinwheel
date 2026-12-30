import Pinwheel.Collective.AlignmentStage

/-! Compose a finite array. The number of surplus contacts is bounded
by the row index alone. Every frame and both stop times are public results. -/
namespace Pinwheel.Collective.Alignment

open Program.StreamingReady Pipeline Cycle Feedback
open Feedback.Drain (Fell)

/-- Two Ready engines, a late contact time and the sense of the first test. -/
structure Stage (bus : Nat) where
  p : Program
  r : Program
  work : Execution bus p
  relay : Execution bus r
  late : Nat
  positive : Bool

def incoming (h : Nat → Stage bus) : Nat → Row
  | 0 => fun _ => true
  | i+1 => pin (h i).relay

def Circuit (h : Nat → Stage bus) (B : Grid) (m n t : Nat) :=
  ∀ i, i < m → Linked (h i).work (h i).relay (t+8*i) n (i+1)
    (h i).late (h i).positive (B i) (incoming h i)

/-- Decode one rise at column j of the first i rows.
For i=0 the pulled-up top is read. -/
def sample (h : Nat → Stage bus) (t i : Nat) : Row :=
  fun j => !incoming h i (t+8*i+8*j+1)

variable {bus m n t i j k : Nat} {B : Grid} {h : Nat → Stage bus}

theorem height (B m n) : count (stream B m) n ≤ m := by
  induction m
  · rw [stream, count.blank]; exact Nat.le_refl _
  rename_i m ih; rw [margin]; cases state (B m) (stream B m) n <;> simp <;> omega

theorem Circuit.provides (c : Circuit h B m n t) (le : i ≤ m) :
    Provides (incoming h i) (t+8*i) n (stream B i) := by
  induction i
  · exact ⟨fun _ _ => ⟨by intro bad; contradiction, fun _ _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  rename_i i ih
  rw [show t+8*(i+1) = t+8*i+8 by omega]
  exact (c i le).chain (ih (by omega)) (height B (i+1) n)

theorem Circuit.data (c : Circuit h B m n t) (le : i ≤ m) (lt : j < n) :
    sample h t i j = stream B i j := by
  have atPin := (c.provides le).bits _ lt
  unfold sample
  cases eq : stream B i j
  · rw [atPin.raised eq _ (by omega) (by omega)]; rfl
  rw [atPin.quiet eq _ (by omega) (by omega)]; rfl

theorem Circuit.optimum (c : Circuit h B m n t) (le : i ≤ m) (hi : j ≤ n) :
    Best B i j (count (sample h t i) j) := by
  suffices count (sample h t i) j = count (stream B i) j by rw [this]; exact correct _ _ _
  induction j
  · rfl
  rename_i j ih; rw [count, ih (by omega), c.data le hi]; rfl

theorem Circuit.stops (c : Circuit h B m n t) (lt : i < m) :
    let prev := count (stream B i) n
    let score := count (stream B (i+1)) n
    let start := t+8*i
    Fell (h i).work (start+8*(n+prev)+4+(h i).late*(score-prev)) ∧
    Fell (h i).relay (start+8*(n+score+1)) := by
  dsimp only
  have up := c.provides (Nat.le_of_lt lt)
  have w := ((c i lt).endWork up (Nat.le_succ_of_le (height B i n))).1.stop
  have r := ((c i lt).endRelay up (height B (i+1) n)).stop
  constructor
  · rw [margin, Nat.add_sub_cancel_left]
    refine Eq.mp (congrArg (Fell _) ?_) w
    cases state (B i) (stream B i) n <;> simp [offset] <;> omega
  rw [stream]
  refine Eq.mp (congrArg (Fell _) ?_) r
  omega

theorem Circuit.answer (c : Circuit h B m n t) (lt : i < m) :
    ∃ k, Best B (i+1) n k ∧ k ≤ i+1 ∧ Fell (h i).relay (t+8*(i+n+k+1)) := by
  refine ⟨_, correct B (i+1) n, height _ _ _, ?_⟩
  refine Eq.mp (congrArg (Fell _) ?_) (c.stops lt).2
  omega

end Pinwheel.Collective.Alignment
