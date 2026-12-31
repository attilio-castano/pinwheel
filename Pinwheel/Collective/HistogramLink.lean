import Pinwheel.Collective.HistogramFinish

/-! A transmitter waiting for a completion sustains the matches
needed to obtain that completion. Only earlier raw samples are used. -/
namespace Pinwheel.Collective.Histogram

open Cycle Program.StreamingReady Pipeline Feedback Feedback.Drain

variable {a t n q f i l j : Nat} {p r : Program} {h : Execution a p} {s : Execution a r}
variable {v : BitVec 2} {w : List Bool}
variable {j₀ : BitVec 7} {g : Guard} {x : Pins}

structure Link (h : Execution a p) (s : Execution a r)
    (j₀ : BitVec 7) (g : Guard) (x : Pins) (f : Nat) : Prop where
  cut : Comparison.Fetch (s.state (f+1)) j₀
  row : r.fetch j₀.toNat = some (.driveWait x g)
  safe : g.limit = .unbounded
  line : ∀ i, f ≤ i → g.matches (s.input i).rawInputs = marker h i

theorem Link.drive (l : Link h s j₀ g x f) (quiet : Silent h f (i+2)) :
    i < f+2 ∨ (s.state i).pins = x := by
  by_cases early : i < f+2
  · exact Or.inl early
  have cut := waitThrough (t := i-2) l.cut l.row l.safe (by omega)
    (fun u left _ => (l.line _ left).trans (quiet u left (by omega)))
  rw [show i-2+2 = i by omega] at cut
  exact Or.inr cut.2.2.2.1

theorem Link.complete (l : Link h s j₀ g x f) (early : f ≤ t) (stop : Finish h f t) :
    WaitRun s j₀ x (s.state (f+1)).remaining f (t+1) := by
  apply waitRun l.cut l.row l.safe
  refine ⟨by omega,(l.line _ (by omega)).trans stop.low,?_⟩
  exact fun i lo hi => (l.line _ lo).trans (stop.prior i lo hi)

theorem Link.drain (l : Link h s j₀ g x f) (cfg : Observer p) (pos : 0 < n)
    (st : Ready h v t 0 n) (start : f ≤ t) (before : Silent h f (t+2))
    (control : ∀ i, t ≤ i → (i < f+2 ∨ (s.state i).pins = x) → (meter v).matchAt h i) :
    Finish h f (t+4*n) ∧ WaitRun s j₀ x (s.state (f+1)).remaining f (t+4*n+1) := by
  have stop := st.finish cfg pos before (fun i le quiet => control i le (l.drive quiet))
  exact ⟨stop,l.complete (by omega) stop⟩

end Pinwheel.Collective.Histogram
