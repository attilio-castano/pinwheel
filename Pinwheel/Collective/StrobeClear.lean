import Pinwheel.Collective.StrobeWindow

/-! Clearing all NOR gates by slowing down the common strobe. Last fetch,
BUSY fall and released idle agree even if a linked gate finishes earlier. -/
namespace Pinwheel.Collective.Strobe

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)

variable {bus t f i j n k m : Nat} {p : Program} {h : Execution bus p}
variable {low : Fin 256} {g : Shape} {b : Bool}

/-- The line at the readout must also be released after the last command. -/
def Resting (h : Execution bus p) (t : Nat) :=
  ∀ i, t ≤ i → (h.state i).pins = {}

def Released (h : Execution bus p) (t : Nat) :=
  ∀ d, d ≤ 4 → (h.state (t-d)).pins = {}

theorem Waiting.finish (w : Waiting g h t 1 low) (last : Alignment.Final h t)
    (hit : contact h t g.sense) :
    Fell h (t+4) ∧ (h.state (t+4)).pins = g.pulse ∧
      Resting h (t+5) := by
  obtain ⟨fetch, pulse⟩ := (w.enter hit).halt
  obtain ⟨pins, off⟩ := Comparison.halts (h := h) (t := t+4) fetch last.last
  refine ⟨⟨by simp [fetch.1,Phase.busy], off⟩,pulse, ?_⟩
  intro i after
  exact (idleAfter (h := h) (t := t+5) (Or.inl off) pins
    (fun j lo _ => last.quiet j (by omega)) after).1.trans last.openPin

theorem Resting.released (hold : Resting h f) (margin : f+4 ≤ t) : Released h t := by
  intro d le; exact hold _ (by omega)

theorem Waiting.after (w : Waiting veto h t n) (silent : Silent h t (t+8)) :
    Waiting veto h (t+8) n ∧ Released h (t+8) := by
  have next := w.skip silent
  exact ⟨next.armed, next.output⟩

theorem Waiting.later (w : Waiting veto h t (n+2)) (hit : contact h t)
    (quiet : Silent h (t+1) (t+16)) :
    Waiting veto h (t+16) (n+1) ∧ Released h (t+16) := by
  have next := (w.hit hit).1
  have later := next.silent (t := t+8) (by omega) (fun i a b => quiet i (by omega) (by omega))
  exact later.after fun i a b => quiet i (by omega) b

/-- k+1 clearing contacts required at this guard. After j strokes
the unfinished guards wait at the same clock. -/
structure Clean (h : Execution bus p) (t k j : Nat) : Prop where
  openLine : Released h (t+16*j)
  still : j ≤ k → Waiting veto h (t+16*j) (k-j+1)
  finished : k < j → Fell h (t+16*k+4) ∧ Resting h (t+16*k+5)

theorem Clean.start (w : Waiting veto h t (k+1)) (line : Released h t) : Clean h t k 0 := by
  exact ⟨line, fun _ => w, fun _ => by omega⟩

theorem Clean.done (stop : Fell h (t+16*k+4) ∧ Resting h (t+16*k+5)) (lt : k < j) :
    Clean h t k j := by
  exact ⟨stop.2.released (by omega), fun _ => by omega, fun _ => stop⟩

theorem Clean.advance (here : Clean h t k j) (last : Alignment.Final h t)
    (hit : contact h (t+16*j))
    (quiet : j < k → Silent h (t+16*j+1) (t+16*(j+1))) :
    Clean h t k (j+1) := by
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · have waiting := here.still (by omega)
    rw [show k-j+1 = (k-(j+1))+2 by omega] at waiting
    have silence := quiet lt; rw [Nat.mul_succ, ← Nat.add_assoc] at silence
    obtain ⟨next, raised⟩ := waiting.later hit silence
    refine ⟨?_,fun _ => ?_,fun _ => by omega⟩
    · rwa [Nat.mul_succ, ← Nat.add_assoc]
    rwa [Nat.mul_succ, ← Nat.add_assoc]
  · subst j
    have ready := here.still (Nat.le_refl _); rw [Nat.sub_self] at ready
    obtain ⟨stop,_,idle⟩ := ready.finish (last.later (by omega)) hit
    exact done ⟨stop, idle⟩ (by omega)
  exact done (here.finished gt) (by omega)

end Pinwheel.Collective.Strobe
