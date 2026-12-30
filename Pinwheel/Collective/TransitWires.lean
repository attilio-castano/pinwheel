import Pinwheel.Collective.TransitClamp

/-! An arbitrary network of labelled transitions. The control is high
only when every owner releases. Any incoming pulse activates the other pin. -/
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

noncomputable def lit (links : E → Prop) (x : Bits E) :=
  decide (∃ e, links e ∧ x e)

noncomputable def step (lane : E → Lane bus) (busAt : E → E → Prop) (j : Nat) (x : Bits E) : Bits E :=
  fun e => lit (busAt e) x && (lane e).allow j

/-- Each edge samples the bus at its source. Delays can differ even
between two readers of the same bus, or from one clock to the next. -/
structure Circuit (node : E → Chip bus) (lane : E → Lane bus)
    (busAt : E → E → Prop) (seed : Bits E) (t n : Nat) : Prop where
  ports : ∀ e, Served (lane e) t n
  launch : ∀ e, ∃ f, Launch relay (node e).run f n ∧ f+lead (seed e) = t
  lines : ∀ e, ∃ (p : E → Fin 3) (c : Tap bus), Clamp c.chip.run t n ∧
    ∀ i, ∃ d a b, (∀ w, d w ≤ 4) ∧ a ≤ 4 ∧ (∀ s, b s ≤ 6) ∧
      ((node e).run.input i).rawInputs =
        pack (!(c.low (i-a) || lit (busAt e) (down node i p d))) ((lane e).level i b)
  last : ∀ e, Alignment.Final (node e).run (clear t n)

theorem detects {p : Program} {h : Execution bus p} {x y : Bool}
    (wire : (h.input i).rawInputs = pack (!x) y) :
    contact h i false = (x && y) := by
  rw [contact,wire]; cases x <;> cases y <;> decide +kernel

theorem Circuit.gated (run : Circuit node lane busAt seed t n) (e) :
    Gated (node e).run (shorted (lane e).leader) false := by
  obtain ⟨p,c,cl,lines⟩ := run.lines e; intro i low
  obtain ⟨d,a,b,_,_,_,line⟩ := lines i
  rw [detects line,Lane.level,low,Bool.false_and,Bool.and_false]

theorem Circuit.sample (run : Circuit node lane busAt seed t n) (lt : j < n) {x}
    (view : Seen node (t+8*j) x relay) (e) :
    contact (node e).run (t+8*j) false = step lane busAt j x e := by
  obtain ⟨p,c,cl,lines⟩ := run.lines e
  obtain ⟨d,a,b,lag,_,skew,line⟩ := lines (t+8*j)
  have off := Clamp.release (c := c) (i := t+8*j-a) cl (by unfold clear; omega)
  have same : Seen node (t+8*j) x := view
  rw [detects line,off,Bool.false_or,same.down p lag,(run.ports e).data lt skew]; rfl

theorem Circuit.train (run : Circuit node lane busAt seed t n) :
    Train relay node t n (step lane busAt) seed := by
  refine ⟨?_,?_,fun _ lt _ obs e => run.sample lt obs e⟩
  · intro e; obtain ⟨f,launch,eq⟩ := run.launch e
    exact ⟨f,launch,eq,(run.gated e).start (run.ports e).leader.shorted (by omega) eq⟩
  intro e j lt; exact (run.gated e).gap (run.ports e).leader.shorted (by omega)

theorem Circuit.blank (run : Circuit node lane busAt seed t n) (e) :
    Silent (node e).run (t+8*n) (clear t n) false := by
  intro i lo hi; rcases Nat.eq_or_lt_of_le lo with rfl|lt
  · obtain ⟨_,_,_,lines⟩ := run.lines e
    obtain ⟨_,_,_,_,_,_,wire⟩ := lines (t+8*n)
    rw [detects wire,(run.ports e).blank,Bool.and_false]
  apply run.gated e
  exact (run.ports e).leader.shorted.edge n (by omega) i (by omega) (by unfold clear at hi; omega) (by omega)

theorem Circuit.drain (run : Circuit node lane busAt seed t n)
    (lo : clear t n ≤ i) (hi : i ≤ clear t n+7*n) (e) :
    contact (node e).run i false := by
  obtain ⟨_,c,cl,lines⟩ := run.lines e
  obtain ⟨d,a,b,_,small,lag,wire⟩ := lines i
  have force := Clamp.pull (c := c) (i := i-a) cl (by omega) (by omega)
  rw [detects wire,force,(run.ports e).clear lo lag]; rfl

end Pinwheel.Collective.Transit
