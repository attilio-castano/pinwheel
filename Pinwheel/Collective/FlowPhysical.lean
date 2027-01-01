import Pinwheel.Collective.FlowMacro
import Pinwheel.Collective.DuplexPolicy

/-! The abstract report supplies the exact payment and contacts used by the
physical execution. No additional reset or service boundary between words. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {u : Action ι} {p : States ι}
  {w v : List (Action ι)}

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (Board Counter plus Dates)
open Skew (Line)
open Cadence (Sample)

variable {a a' t : Nat} {b : Board a ι} {r d : Counter ι}
  {x : Program} {h : Execution a x} {mask : Nat → Pair}
  {x' : Program} {rx : Execution a' x'} {policy : Line}

theorem Realizes.handoff {m : Report ι} (ok : Realizes g (forget p) w m) (z : connect b g t w)
    (warm : Ready b g t p (plus m.offers r) (plus m.holds d))
    (fr : ∀ i ∈ g, 0 < r i) (fd : ∀ i ∈ g, 0 < d i) :
    ∃ p', Ready b g (t+12*w.length) p' r d ∧ forget p' = m.finish ∧
      observed b g t w.length = m.words := by
  rw [←ok p rfl] at warm ⊢
  obtain ⟨u,e⟩ := perform (r:=r) (d:=d) z warm fr fd
  exact ⟨_,u,rfl,observes e⟩

theorem handoff (ok : Valid w) (z : connect b g t w)
    (warm : Ready b g t p (plus (run g (forget p) w).offers r) (plus (run g (forget p) w).holds d))
    (fr : ∀ i ∈ g, 0 < r i) (fd : ∀ i ∈ g, 0 < d i) :
    ∃ p', Ready b g (t+12*w.length) p' r d ∧ forget p' = (run g (forget p) w).finish ∧
      observed b g t w.length = (run g (forget p) w).words := by
  exact (ordered_macro ok).handoff z warm fr fd

theorem Realizes.physical {result : Report ι} (ok : Realizes g (forget initial) w result) (z : Given b g t w)
    (clear : Clear b g (stop t w.length) w.length)
    (still : Still b g (stop t w.length) w.length)
    (conf : CounterAt b g h mask t w) (q : Policy h rx t w.length policy) :
    let k := total mask t result.words
    observed b g t (w.length+1) = result.words++[empty] ∧
    Dates b g (stop t w.length) w.length result.offers result.holds ∧
    Sample rx (t+1) (stamp t w.length k) (policy k) := by
  rw [←ok initial rfl]
  exact Duplex.physical z clear still conf q

theorem physical (ok : Valid w) (z : Given b g t w)
    (clear : Clear b g (stop t w.length) w.length)
    (still : Still b g (stop t w.length) w.length)
    (conf : CounterAt b g h mask t w) (q : Policy h rx t w.length policy) :
    let result := run g (forget initial) w
    let k := total mask t result.words
    observed b g t (w.length+1) = result.words++[empty] ∧
    Dates b g (stop t w.length) w.length result.offers result.holds ∧
    Sample rx (t+1) (stamp t w.length k) (policy k) := by
  exact (ordered_macro ok).physical z clear still conf q

end Pinwheel.Collective.Flow
