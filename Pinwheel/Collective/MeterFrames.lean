import Pinwheel.Collective.BlocksCompose
import Pinwheel.Collective.MeterStream

/-! Recognize refinements on raw samples without prescribing a unique waveform. -/
namespace Pinwheel.Collective.Meter

open Cycle Program.StreamingReady Pipeline Feedback
open Feedback.Drain (Fell)
open Histogram (marker Silent)

variable {a f t u n i j q : Nat} {p : Program} {h : Execution a p} {d : Profile}
variable {w : List Bool}
open Blocks

variable {k m : Nat} {u₁ u₂ : List Bool}

def Frame (d : Profile) (h : Execution a p) (t k : Nat) :=
  List.ofFn fun i : Fin k => d.matchAt h (t+i.val)

def Envelope (d : Profile) (h : Execution a p) (t k j : Nat) (w : List Bool) :=
  j < k ∧ ∀ i (hi : i < w.length),
    (w[i] = true → d.matchAt h (t+k*i+j)) ∧
    (w[i] = false → ∀ m, m < k → d.matchAt h (t+k*i+m) = false)

theorem Reads.append (l : Reads d h t u₁) (r : Reads d h (t+u₁.length) u₂) :
    Reads d h t (u₁++u₂) := by
  intro i hi
  by_cases early : i < u₁.length
  · rw [List.getElem_append_left early]
    exact l i early
  have le : u₁.length ≤ i := by omega
  rw [List.length_append] at hi
  rw [List.getElem_append_right le,show t+i = t+u₁.length+(i-u₁.length) by omega]
  exact r _ (by omega)

theorem frameRead (d : Profile) (h : Execution a p) (t k : Nat) :
    Reads d h t (Frame d h t k) := by
  intro i hi
  simp [Frame]

theorem Envelope.first {b : Bool} (ok : Envelope d h t k j (b::w)) :
    Shape k j b (Frame d h t k) := by
  have e := ok.2 0 (by simp)
  simp at e
  refine ⟨ok.1,List.length_ofFn,?_⟩
  cases b
  · rw [if_neg (by decide)]
    apply List.ext_getElem
    · simp [Frame,off]
    intro i hi _
    have lt : i < k := by simpa [Frame] using hi
    simp [Frame,off,e.2 rfl i lt]
  simp [Frame,ok.1,e.1 rfl]

theorem Envelope.tail {b : Bool} (ok : Envelope d h t k j (b::w)) :
    Envelope d h (t+k) k j w := by
  refine ⟨ok.1,?_⟩
  intro i hi
  have step := ok.2 (i+1) (by simpa using hi)
  rw [Nat.mul_succ,show t+(k*i+k) = t+k+k*i by omega] at step
  exact step

theorem Envelope.packed (ok : Envelope d h t k j w) :
    ∃ u, Reads d h t u ∧ Packed k j u w := by
  induction w generalizing t
  · exact ⟨[],fun _ hi => False.elim (by simp at hi),.nil⟩
  rename_i b w ih
  obtain ⟨u,seen,r⟩ := ih ok.tail
  refine ⟨_,(frameRead d h t k).append ?_,.cons ok.first r⟩
  simpa [Frame] using seen

end Pinwheel.Collective.Meter
