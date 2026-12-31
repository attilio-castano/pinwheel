import Pinwheel.Collective.HistogramReply

/-! From the two joint waveforms to the predicates seen by the
two sampled waits. Slot starts advance by the public period. -/
namespace Pinwheel.Collective.Histogram

open Program.StreamingReady Pipeline
open Feedback.PairClock (pack)

variable {a t f i u c e q l r : Nat} {p d z : Program}
  {h : Execution a p} {k : Execution a d} {s : Execution a z}
variable {n : Nat} {σ : Skew} {x : Slot} {xs : List Slot} {v : BitVec 2} {u₁ u₂ : List Bool}

def Wave (h : Execution a p) (k : Execution a d) (n : Nat) (σ : Skew) :
    Nat → List Slot → Prop
  | _, [] => True
  | t, x :: xs =>
    (∀ i, i < period n →
      (h.input (t+i)).rawInputs = pack (wireA n σ x i) (wireB n σ x i) ∧
      (k.input (t+i)).rawInputs = (h.input (t+i)).rawInputs) ∧
    Wave h k n σ (t+period n) xs

theorem reading (all : ∀ i, i < u₁.length →
    u₁[i]? = some ((meter v).matchAt h (t+i))) : (meter v).sees h t u₁ := by
  induction u₁ generalizing t
  · trivial
  rename_i b w ih
  refine ⟨?_,ih ?_⟩
  · exact (Option.some.inj (all 0 (by simp))).symm
  intro i lo
  rw [show t+1+i = t+(i+1) by omega]
  exact all (i+1) (by simp [lo])

theorem sequence (one : (meter v).sees h t u₁)
    (rest : (meter v).sees h (t+u₁.length) u₂) : (meter v).sees h t (u₁++u₂) := by
  induction u₁ generalizing t
  · exact rest
  rename_i b w ih
  refine ⟨one.1,ih one.2 ?_⟩
  rw [show t+1+w.length = t+(b::w).length by simp; omega]
  exact rest

theorem Wave.seen (size : 2 ≤ n) (wave : Wave h k n σ t xs) :
    (meter 1).sees h t (cx n σ xs) ∧ (meter 2).sees k t (ex n σ xs) := by
  induction xs generalizing t
  · exact ⟨trivial,trivial⟩
  rename_i x xs ih
  obtain ⟨curr,rest⟩ := wave
  obtain ⟨c,e⟩ := ih rest
  rw [cx,ex,List.flatMap_cons,List.flatMap_cons]
  constructor
  · refine sequence (reading ?_) ?_
    · intro i lt
      rw [cLong size] at lt
      rw [Cycle.Profile.matchAt,(curr i lt).1,(exclusive _ _).1]
      exact cWire size σ x lt
    rw [cLong size]
    exact c
  refine sequence (reading ?_) ?_
  · intro i lt
    rw [eLong size] at lt
    rw [Cycle.Profile.matchAt,(curr i lt).2,(curr i lt).1,(exclusive _ _).2]
    exact eWire size σ x lt
  rw [eLong size]
  exact e

end Pinwheel.Collective.Histogram
