import Pinwheel.Collective.AlternateBoot

/-! A guard still waiting at raw u is already known to be
released at u+2. A guard that finished earlier is also released
there. This is the half-period needed by the opposite bank. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}

structure Drain (h : Execution bus p) (t k j : Nat) : Prop where
  live : j ≤ k → Armed h (t+4*j) (k-j+1)
  done : k < j → Fell h (t+4*k+4) ∧ Resting h (t+4*k+5)

theorem Drain.start (go : Armed h t (k+1)) : Drain h t k 0 := by
  exact ⟨fun _ => go,fun _ => by omega⟩

theorem Drain.open (run : Drain h t k j) : (h.state (t+4*j+2)).pins = {} := by
  by_cases more : j ≤ k
  · exact (run.live more).pins
  exact (run.done (by omega)).2 _ (by omega)

theorem Drain.next (run : Drain h t k j) (last : Alignment.Final h t)
    (hit : contact h (t+4*j)) : Drain h t k (j+1) := by
  rcases Nat.lt_trichotomy j k with before|eq|after
  · have wait := run.live (by omega)
    rw [show k-j+1 = k-(j+1)+2 by omega] at wait
    refine ⟨fun _ => ?_,fun _ => by omega⟩
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (matchAt wait hit).1
  · subst j
    have wait := run.live (Nat.le_refl _)
    rw [Nat.sub_self] at wait
    obtain ⟨fell,_,endAt⟩ := wait.finish (last.later (by omega)) hit
    exact ⟨fun _ => by omega,fun _ => ⟨fell,endAt⟩⟩
  exact ⟨fun _ => by omega,fun _ => run.done after⟩

end Pinwheel.Collective.Alternate
