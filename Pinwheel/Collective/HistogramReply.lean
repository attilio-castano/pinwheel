import Pinwheel.Collective.HistogramBus

/-! Spend the remaining credits with the two wires in opposite
states. The middle handoff starts five clocks after the first fall. -/
namespace Pinwheel.Collective.Histogram

open Program.StreamingReady Pipeline
open Feedback.PairClock (pack)

variable {a t f i u c e q l r : Nat} {p d z : Program}
  {h : Execution a p} {k : Execution a d} {s : Execution a z}

def leftStop (t u l : Nat) := t+u+4*l
def rightStop (c r : Nat) := c+5+4*r

def Answer (h : Execution a p) (k : Execution a d) (s : Execution a z) (c e : Nat) :=
  Feedback.Drain.Fell h c ∧ Feedback.Drain.Fell k e ∧ Feedback.Drain.Fell s (e+4)

theorem Tail.payC (w : Tail h k s t f u) (cfg : Observer p) (pos : 0 < l)
    (st : Ready h 1 t 0 l) (before : Silent h f (t+2)) :
    Finish h f (leftStop t u l) ∧ WaitRun s 1 holdB (s.state (f+1)).remaining f
      (leftStop t u l+1) := by
  have le := w.latest
  obtain ⟨start,none⟩ := st.delay pos w.early
  rw [Nat.zero_sub] at start
  apply w.linkC.drain cfg pos start (by omega) (before.join none)
  intro i lo on
  rw [(w.firstHold (by omega) on).1]
  exact decide_eq_true lo

theorem Tail.next (w : Tail h k s t f u) (pos : 0 < r) (small : q ≤ 2)
    (st : Ready k 2 t q r) (ct : t ≤ c)
    (seq : WaitRun s 1 holdB (s.state (f+1)).remaining f (c+1)) :
    Ready k 2 (c+5) 0 r ∧ Silent k (c+3) (c+5+2) := by
  have miss : ∀ i, i < c+5-t → (meter 2).matchAt k (t+i) = false := by
    intro i bound
    refine (w.firstHold (by omega) ?_).2
    by_cases early : t+i < f+2
    · exact Or.inl early
    exact Or.inr (seq.drive _ (by omega) (by omega))
  obtain ⟨finish,quiet⟩ := st.delay pos miss
  rw [show t+(c+5-t) = c+5 by omega,show q-(c+5-t) = 0 by omega] at finish
  refine ⟨finish,fun i lo hi => quiet i (by omega) (by omega)⟩

theorem Tail.payE (w : Tail h k s t f u) (cfg : Observer d) (pos : 0 < r)
    (st : Ready k 2 (c+5) 0 r) (before : Silent k (c+3) (c+5+2)) (ct : t ≤ c)
    (seq : WaitRun s 1 holdB (s.state (f+1)).remaining f (c+1)) :
    Finish k (c+3) (rightStop c r) ∧ Feedback.Drain.Fell s (rightStop c r+4) := by
  have bound := w.latest
  have link := w.linkE (c := c+3) (by omega) seq.fetch
  obtain ⟨stop,hold⟩ := link.drain cfg pos st (by omega) before
    (fun _ lo drive => w.secondHold (by omega) (drive.resolve_left (by omega)))
  have cut : Comparison.Fetch (s.state (rightStop c r+4)) 3 := hold.fetch
  refine ⟨stop,by simp [cut.1,Phase.busy],?_⟩
  exact (Comparison.halts cut w.halt).2

theorem Tail.answer (w : Tail h k s t f u) (one : Observer p) (two : Observer d)
    (pos : 0 < l) (more : 0 < r) (small : q ≤ 2)
    (st : Ready h 1 t 0 l) (before : Silent h f (t+2)) (next : Ready k 2 t q r) :
    Answer h k s (leftStop t u l) (rightStop (leftStop t u l) r) := by
  have ct : t ≤ leftStop t u l := by unfold leftStop; omega
  obtain ⟨stop,seq⟩ := w.payC one pos st before
  obtain ⟨go,quiet⟩ := w.next more small next ct seq
  obtain ⟨finish,last⟩ := w.payE two more go quiet ct seq
  exact ⟨stop.fell,finish.fell,last⟩

end Pinwheel.Collective.Histogram
