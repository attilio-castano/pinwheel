import Pinwheel.Collective.TimedHandoff

/-! One count implements a wait. The final guard pulse and the
return to idle are indistinguishable at a passive input. -/
namespace Pinwheel.Collective.Timed

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe
open Allocation (copy quietPin together)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {x y z : Line}
variable {v : Fin 3} {lag : Lag}

theorem closed (w : Waiting copy h (t-1) 1)
    (pos : 0 < t) (le : t ≤ u) (silent : Silent h (t-1) u) (on : contact h u)
    (lo : t+1 ≤ i) (hi : i < u+4) : (h.state i).pins = Mirror.shade := by
  by_cases old : i ≤ u+2
  · exact w.rest (by omega) old silent
  rw [show i = u+3 by omega]
  exact ((w.silent (by omega) silent).enter on).2.2.2.2.2

theorem Listen.fire (link : Listen h x t k) (data : Signal x t z)
    (hit : First z j) (fit : j ≤ k) : ∃ d, Fires h t j d := by
  obtain ⟨f,start,eq⟩ := link.start
  have wait := start.begin.1
  rw [show f+5 = t-1 by omega] at wait
  obtain ⟨d,lag,no,yes⟩ := link.poll data hit fit
  have live := wait.silent (by omega) no
  obtain ⟨edge,last,idle⟩ := live.finish (link.last.later (by omega)) yes
  rw [show t+4*j+d+4 = t+4*j+4+d by omega] at edge last
  refine ⟨d,lag,⟨by omega,?_,by simp [edge.2,Program.StreamingReady.Phase.busy]⟩,?_,?_⟩
  · intro i lo hi
    exact edge.priorBusy (fun a start _ => link.last.quiet a (by omega)) hi
  · intro i lo hi
    exact closed wait (by omega) (by omega) no yes lo (by omega)
  intro i lo
  rcases Nat.eq_or_lt_of_le lo with rfl|lt
  · exact last
  exact idle _ (by omega)

theorem Listen.release (link : Listen h x t k) (data : Signal x t z)
    (hit : First z j) (fit : j ≤ k) :
    Alarm h t j ∧ ∀ v lag, Signal (quietPin h v lag) (t+5) (arrives j) := by
  obtain ⟨d,done⟩ := link.fire data hit fit
  exact ⟨⟨d,done.skew,done.alarm⟩,done.handoff⟩

end Pinwheel.Collective.Timed
