import Pinwheel.Collective.HistogramMeter

/-! A matched credit spends four raw clocks. The final one
returns a low marker exactly one pre-edge sample after the BUSY fall. -/
namespace Pinwheel.Collective.Histogram

open Cycle Program.StreamingReady Pipeline Feedback Feedback.Drain

variable {a t n q f i l j : Nat} {p r : Program} {h : Execution a p} {s : Execution a r}
variable {v : BitVec 2} {w : List Bool}

def group (h : Execution a p) (v : BitVec 2) (t : Nat) :=
  [true,(meter v).matchAt h (t+1),(meter v).matchAt h (t+2),(meter v).matchAt h (t+3)]

structure Finish (h : Execution a p) (f t : Nat) : Prop where
  fell : Fell h t
  low : marker h (t+1) = true
  prior : Silent h f (t+1)

theorem Ready.four (go : (meter v).matchAt h t) (st : Ready h v t 0 (n+2)) :
    Ready h v (t+4) 0 (n+1) ∧ Silent h (t+2) (t+4+2) := by
  have seen : (meter v).sees h t (group h v t) := ⟨go,rfl,rfl,rfl,trivial⟩
  have debit : hits 4 0 (group h v t) = 1 := by
    simp [group,hits,tick]
  have next : act 4 (group h v t) 0 = 0 := by simp [group,act,tick]
  have ok := Ready.consume (q := 0) (show 0 < n+1 by omega) seen
    (by rw [debit,show 1+(n+1)=n+2 by omega]; exact st)
  rw [next] at ok
  exact ok

theorem Ready.last (cfg : Observer p) (go : (meter v).matchAt h t)
    (st : Ready h v t 0 1) : Finish h (t+2) (t+4) := by
  have hi : (meter v).live (h.state (t+3)) 3 0 ∧ (h.state (t+3)).pc = 0 :=
    lastEnter st.1 st.2 go
  have cut : Fetch (h.state (t+4)) 1 := lastHigh hi.1 hi.2 (by simp [meter])
  obtain ⟨fell,idle⟩ := cut.done cfg.1
  refine ⟨fell,?_,?_⟩
  · exact (congrArg (fun p : Pins => p.enabled[1]) idle.2).trans cfg.2
  intro i lo le
  have cases : i = t+2 ∨ i = t+3 ∨ i = t+4 := by omega
  rcases cases with rfl|rfl|rfl
  · exact quietPin st.1
  · exact quietPin hi.1
  simp [marker,cut.2.2]

theorem Ready.finish (cfg : Observer p) (pos : 0 < n) (st : Ready h v t 0 n)
    (before : Silent h f (t+2))
    (go : ∀ i, t ≤ i → Silent h f (i+2) → (meter v).matchAt h i) :
    Finish h f (t+4*n) := by
  induction n generalizing t
  · omega
  rename_i n ih
  have yes := go t (Nat.le_refl _) before
  cases n
  · have last := st.last cfg yes
    exact ⟨last.fell,last.low,before.join last.prior⟩
  rename_i n
  obtain ⟨next,none⟩ := st.four yes
  rw [show t+4*(n+1+1) = t+4+4*(n+1) by omega]
  exact ih (by omega) next (before.join none) (fun i le => go i (by omega))

end Pinwheel.Collective.Histogram
