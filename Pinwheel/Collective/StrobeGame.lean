import Pinwheel.Collective.StrobeWires

/-! One local falling BUSY edge suffices to recover an entire coordinate,
and to decide every minimax bound at its position. -/
namespace Pinwheel.Collective.Strobe

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)
open Remoteness (Bits)
open Alignment (Provider Duplex pin strobe)
open Feedback.PairClock (pack)
open Remoteness (Arena Solves Hits decode)

variable {V : Type} {bus t f i j n k m : Nat} {node : V → Chip bus}
variable {s : Provider bus} {owners : List (Provider bus)} {b : Bool}
variable {ports : V → List (Provider bus)} {next : V → List V} {seed : Bits V}

def read (t n i : Nat) := n-(i-(startClear t n+4))/16

def Static (ports : V → List (Provider bus)) (on : Bits V) (n : Nat) :=
  ∀ v j, j < n → permission (ports v) j = on v

def Drop {p : Program} (h : Execution bus p) (i : Nat) :=
  (h.state i).phase.busy ∧ (h.state (i+1)).phase.busy = false

theorem completed {p : Program} {h : Execution bus p} (fall : Fell h i) : Drop h i := by
  exact ⟨fall.1, by simp [fall.2, Phase.busy]⟩

theorem unique {p : Program} {h : Execution bus p} (last : Alignment.Final h t)
    (fall : Fell h f) (pins : Resting h (f+1)) (le : t ≤ f)
    (other : Drop h i) (after : t ≤ i) : i = f := by
  rcases Nat.lt_trichotomy i f with lt|eq|gt
  · have before := fall.priorBusy (t := i+1) (fun j lo _ => last.quiet j (by omega)) lt
    simp [other.2] at before
  · exact eq
  have idle := idleAfter (h := h) (t := f+1) (Or.inl fall.2) ((pins _ (Nat.le_refl _)).trans last.openPin.symm)
    (fun j lo _ => last.quiet j (by omega)) gt
  have busy := other.1; rcases idle.2 with a|a <;> simp [a,Phase.busy] at busy

theorem Wires.read (net : Wires node s ports next seed t n) (v : V)
    (after : startClear t n ≤ i) (drop : Drop (node v).run i) :
    Strobe.read t n i = hits (orbit (update ports next) seed) v n := by
  obtain ⟨fall, off⟩ := net.board.time v
  have eq := unique (net.last v) fall off (by unfold stop; omega) drop after
  have small := hits.le (orbit (update ports next) seed) v n; rw [eq,Strobe.read,stop]; omega

theorem Static.trace {a : Arena V} (ok : Static ports a.allowed n) (le : j ≤ n) :
    orbit (update ports a.moves) (fun _ => false) j = Remoteness.run (Remoteness.step a) j := by
  induction j
  · rfl
  rename_i j ih; rw [orbit, ih (by omega), Remoteness.run]
  funext v; rw [update, ok v _ le]; rfl

theorem Static.count {a : Arena V} (ok : Static ports a.allowed n) (v : V) (le : j ≤ n) :
    hits (orbit (update ports a.moves) (fun _ => false)) v j = Hits (Remoteness.step a) v j := by
  induction j
  · rfl
  rename_i j ih; rw [hits, Hits, ih (by omega), ok.trace (a := a) le]

theorem Wires.solves {a : Arena (Fin m)} {chips : Fin m → Chip bus}
    {pays : Fin m → List (Provider bus)}
    (net : Wires chips s pays a.moves (fun _ => false) t n)
    (ok : Static pays a.allowed n) (enough : m < n) (v : Fin m) :
    (∃ i, startClear t n ≤ i ∧ Drop (chips v).run i) ∧
    ∀ i, startClear t n ≤ i → Drop (chips v).run i →
      let result := decode n (Strobe.read t n i)
      Solves a v result ∧ ∀ j, Remoteness.run (Remoteness.step a) j v = result.bit j := by
  constructor
  · exact ⟨_,by unfold stop; omega,completed (net.board.time v).1⟩
  intro i after drop; rw [net.read v after drop, ok.count (a := a) v (Nat.le_refl _)]
  exact ⟨Remoteness.score enough _, Remoteness.recover (Remoteness.step.reverses a) enough v⟩

end Pinwheel.Collective.Strobe
