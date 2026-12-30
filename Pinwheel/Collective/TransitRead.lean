import Pinwheel.Collective.TransitWires

/-! Complete the arbitrary network. Each transition's activity is
readable at BUSY. A duplex source records the union of any chosen group. -/
namespace Pinwheel.Collective.Transit

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)
open Remoteness (Bits)
open Alignment (Provider Duplex pin strobe)
open Feedback.PairClock (pack)
open Strobe

variable {V E : Type} {bus t f i j n k m : Nat}
open Classical

variable {node : E → Chip bus} {lane : E → Lane bus} {busAt : E → E → Prop}
    {seed : Bits E}
variable {p : Program}

variable {h : Execution bus p}


theorem drain (wait : Waiting relay h f (k+1)) (last : Alignment.Final h f)
    (active : ∀ i, f ≤ i → i ≤ f+7*k → contact h i false) :
    Fell h (f+7*k+4) ∧ Resting h (f+7*k+5) := by
  induction k generalizing f
  · obtain ⟨off,_,idle⟩ := wait.finish last (active f (by omega) (by omega))
    exact ⟨off,idle⟩
  rename_i k ih; have go := (wait.hit (active f (by omega) (by omega))).1
  rw [show f+7*(k+1) = f+7+7*k by omega]
  exact ih go (last.later (by omega)) (fun i a b => active i (by omega) (by omega))

noncomputable def trace (lane : E → Lane bus) (busAt : E → E → Prop) (seed : Bits E) :=
  orbit (step lane busAt) seed

def fall (t n x : Nat) := clear t n+7*(n-x)+4

def activity (t n i : Nat) := n-(i-(clear t n+4))/7

theorem Circuit.finish (run : Circuit node lane busAt seed t n) (e) :
    let u := fall t n (hits (trace lane busAt seed) e n)
    Fell (node e).run u ∧ Resting (node e).run (u+1) := by
  have begin := (run.train.loaded (Nat.le_refl _) e).armed.silent (t := clear t n)
    (by unfold clear; omega) (run.blank e)
  apply Transit.drain begin (run.last e)
  intro i a b; exact run.drain a (by omega) e

theorem Circuit.count (run : Circuit node lane busAt seed t n) (e)
    (after : clear t n ≤ i) (stop : Drop (node e).run i) :
    activity t n i = hits (trace lane busAt seed) e n := by
  obtain ⟨off,idle⟩ := run.finish e
  have equal := Strobe.unique (run.last e) off idle (by unfold fall; omega) stop after
  have le := hits.le (trace lane busAt seed) e n; rw [activity,equal,fall]; omega

def Monitor (node : E → Chip bus) (s : Provider bus) (view : E → Prop) (t n : Nat) :=
  ∃ p, ∀ i, i+4 < clear t n → ∃ d, (∀ e, d e ≤ 1) ∧
    (s.source.input i).rawInputs[0] = !lit view (down node i p d)

variable {s : Provider bus} {view : E → Prop} {bits : Bits Nat}

theorem monitor (c : Tap bus) (cl : Clamp c.chip.run t n) (p : E → Fin 3)
    (wire : ∀ i, ∃ d a, (∀ e, d e ≤ 1) ∧ (s.source.input i).rawInputs[0] =
      !(c.low (i-a) || lit view (down node i p d))) : Monitor node s view t n := by
  refine ⟨p,?_⟩; intro i lt
  obtain ⟨d,a,b,line⟩ := wire i
  exact ⟨d,b,by rw [line,Clamp.release (c := c) cl (by omega),Bool.false_or]⟩

theorem Circuit.read (run : Circuit node lane busAt seed t n)
    (tx : Sends s t (n+1) bits) (wire : Monitor node s view t n) (lt : j < n) :
    (!received s t j) = lit view (trace lane busAt seed (j+1)) := by
  obtain ⟨p,line⟩ := wire
  obtain ⟨d,delay,value⟩ := line (t+8*j+5) (by unfold clear; omega)
  have here : Seen node (t+8*(j+1)) (trace lane busAt seed (j+1)) := (run.train.loaded lt).seen
  have same : down node (t+8*j+5) p d = trace lane busAt seed (j+1) := by
    rw [← here.down p (d := fun e => 3+d e) (fun e => by have := delay e; omega)]
    funext e; unfold down; rw [show t+8*j+5-d e = t+8*(j+1)-(3+d e) by omega]
  rw [tx.reply (by omega),value,same,Bool.not_not]

end Pinwheel.Collective.Transit
