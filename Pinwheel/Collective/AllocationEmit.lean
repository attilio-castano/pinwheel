import Pinwheel.Collective.AllocationAperture

/-! From the physical guard to a reusable pulse stream. These are
two operations on a common alphabet with a six-clock delay. -/
namespace Pinwheel.Collective.Allocation

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Stream}
variable {v : Fin 3} {lag : Lag}

theorem Running.copying (a : Running copy h t m n z) (tail : Tail n k z)
    (stop : Found z m (n+1) u) : Emits h t m z := by
  intro v lag j _
  rcases Nat.lt_or_ge j u with lt|le
  · exact (a.before stop lt).copying
  obtain ⟨d,last⟩ := a.terminal stop
  apply last.free (by omega)
  rcases Nat.eq_or_lt_of_le le with rfl|after
  · exact stop.2.1
  have count := more z (show u+1 ≤ j from after)
  rw [stop.2.complete] at count
  exact tail.saturated count

theorem Running.vetoing (a : Running veto h t m c z)
    (stop : Found z m (c+1) u) : Emits h t m (fun j => ¬take c z j) := by
  intro v lag j _
  by_cases lt : j < u
  · have same : take c z j ↔ z j := by
      refine ⟨And.left,fun yes => ⟨yes,?_⟩⟩
      have le := more z (show j+1 ≤ u from lt)
      rw [hits,Pooling.bit,if_pos yes] at le
      have := stop.2.2
      omega
    dsimp only
    rw [propext same]
    exact (a.before stop lt).vetoing
  obtain ⟨d,last⟩ := a.terminal stop
  apply last.free (by omega)
  intro yes
  have le := more z (show u ≤ j by omega)
  have := stop.2.2
  have := yes.2
  omega

end Pinwheel.Collective.Allocation
