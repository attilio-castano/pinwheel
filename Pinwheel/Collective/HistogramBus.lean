import Pinwheel.Collective.HistogramLink

/-! One B transmitter becomes the reader. Its two parked phases
are part of the measured timing, including the first skewed boundary. -/
namespace Pinwheel.Collective.Histogram

open Program.StreamingReady Pipeline
open Feedback.PairClock (pack)

variable {a t f i u c e q l r : Nat} {p d z : Program}
  {h : Execution a p} {k : Execution a d} {s : Execution a z}

def askC : Guard := {mask := 1, expected := 0}
def askE : Guard := {mask := 2, expected := 0}
def holdB : Pins := {enabled := 2}
def holdA : Pins := {enabled := 4}

def bus (x : Pins) (a b : Bool) :=
  pack (a && !x.enabled[2]) (b && (!x.enabled[0] && !x.enabled[1]))

structure Tail (h : Execution a p) (k : Execution a d) (s : Execution a z)
    (t f u : Nat) : Prop where
  lag : u ≤ 1
  start : t ≤ f+2
  latest : f+2 ≤ t+1
  first : Comparison.Fetch (s.state (f+1)) 1
  rowC : z.fetch 1 = some (.driveWait holdB askC)
  rowE : z.fetch 2 = some (.driveWait holdA askE)
  halt : z.fetch 3 = some .halt
  parked : ∀ i, t ≤ i → i < f+2 → (s.state i).pins = holdB
  source : ∀ i, f ≤ i → (s.input i).rawInputs = pack (!marker h i) (!marker k i)
  data : ∀ i, t ≤ i → ∃ b, (t+1 ≤ i → b = true) ∧
    (h.input i).rawInputs = bus (s.state i).pins (decide (t+u ≤ i)) b ∧
    (k.input i).rawInputs = (h.input i).rawInputs

theorem senses : ∀ a b, askC.matches (pack (!a) (!b)) = a ∧
    askE.matches (pack (!a) (!b)) = b := by
  decide +kernel

theorem exclusive : ∀ a b, (meter 1).guard.matches (pack a b) = (a && !b) ∧
    (meter 2).guard.matches (pack a b) = (b && !a) := by
  decide +kernel

theorem Tail.linkC (w : Tail h k s t f u) : Link h s 1 askC holdB f := by
  refine ⟨w.first,w.rowC,rfl,?_⟩
  intro i le
  rw [w.source i le,(senses _ _).1]

theorem Tail.linkE (w : Tail h k s t f u) (le : f ≤ c)
    (cut : Comparison.Fetch (s.state (c+1)) 2) : Link k s 2 askE holdA c := by
  refine ⟨cut,w.rowE,rfl,?_⟩
  intro i ci
  rw [w.source i (by omega),(senses _ _).2]

theorem Tail.early (w : Tail h k s t f u) (j : Nat) (small : j < u) :
    (meter 1).matchAt h (t+j) = false := by
  obtain ⟨b,_,eq,_⟩ := w.data (t+j) (by omega)
  rw [Cycle.Profile.matchAt,eq,bus,(exclusive _ _).1]
  simp [show ¬ t+u ≤ t+j by omega]

theorem Tail.firstHold (w : Tail h k s t f u) (lo : t ≤ i)
    (on : i < f+2 ∨ (s.state i).pins = holdB) :
    (meter 1).matchAt h i = decide (t+u ≤ i) ∧ (meter 2).matchAt k i = false := by
  obtain ⟨b,_,eq,pair⟩ := w.data i lo
  have pin := on.elim (w.parked _ lo) id
  rw [Cycle.Profile.matchAt,Cycle.Profile.matchAt,pair,eq,pin,bus,(exclusive _ _).1,
    (exclusive _ _).2]
  simp [holdB]

theorem Tail.secondHold (w : Tail h k s t f u) (lo : t+1 ≤ i)
    (on : (s.state i).pins = holdA) : (meter 2).matchAt k i := by
  obtain ⟨b,openB,eq,pair⟩ := w.data i (by omega)
  rw [Cycle.Profile.matchAt,pair,eq,on,bus,(exclusive _ _).2,openB lo]
  simp [holdA]

end Pinwheel.Collective.Histogram
