import Pinwheel.Collective.AllocationTests

/-! An ordinary event has four reliable samples. On the terminal
event the guard instead gives one pulse sample followed by idle. -/
namespace Pinwheel.Collective.Allocation

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Stream}
variable {v : Fin 3} {lag : Lag}

def Present (g : Shape) (h : Execution bus p) (t : Nat) (b : Prop) :=
  ∀ i, t+5 ≤ i → i ≤ t+8 → (h.state i).pins = if b then g.pulse else g.rest

structure Terminal (g : Shape) (h : Execution bus p) (t d : Nat) : Prop where
  lag : d < 2
  fell : Feedback.Drain.Fell h (t+4+d)
  final : (h.state (t+4+d)).pins = g.pulse
  rest : Resting h (t+5+d)

theorem Running.before (a : Running g h t m c z) (stop : Found z m (c+1) u) (lt : j < u) :
    Present g h (t+12*j) (z j) := by
  obtain ⟨fit,yes,eq⟩ := stop
  have le := more z (show j+1 ≤ u from lt)
  have live := a.ready (j := j) (by omega) (Nat.le_trans (more _ (by omega : j ≤ u)) (by omega))
  intro i lo hi
  by_cases on : z j
  · rw [if_pos on]
    rw [hits,Pooling.bit,if_pos on] at le
    rw [show c - hits z j+1 = (c - hits z j-1)+2 by omega] at live
    obtain ⟨d,one,w,e⟩ := a.trigger (by omega) on live
    exact (w.hit e).2 i (by omega) (by omega)
  rw [if_neg on]
  exact live.rest (by omega) (by omega) (a.silent (by omega) on)

theorem Running.terminal (a : Running g h t m c z) (stop : Found z m (c+1) u) :
    ∃ d, Terminal g h (t+12*u) d := by
  obtain ⟨fit,yes,eq⟩ := stop
  have live := a.ready fit (by omega)
  rw [show c - hits z u+1 = 1 by omega] at live
  obtain ⟨d,one,w,e⟩ := a.trigger fit yes live
  obtain ⟨fall,last,rest⟩ := w.finish (a.last.later (by omega)) e
  refine ⟨d,one,?_,?_,?_⟩
  · rwa [show t+12*u+4+d = t+12*u+d+4 by omega]
  · rwa [show t+12*u+4+d = t+12*u+d+4 by omega]
  rwa [show t+12*u+5+d = t+12*u+d+5 by omega]

theorem Running.time (a : Running g h t m c z) (stop : Found z m (c+1) u) :
    ∃ d, d < 2 ∧ Alternate.Edge h t (t+12*u+4+d) := by
  obtain ⟨d,last⟩ := a.terminal stop
  exact publicEdge a.last (by omega) ⟨d,last.lag,last.fell,last.rest⟩

end Pinwheel.Collective.Allocation
