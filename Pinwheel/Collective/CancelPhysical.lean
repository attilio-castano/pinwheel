import Pinwheel.Collective.CancelRead

/-! A common interface for ordered agreements and odd witnesses. All device and wiring premises are explicit. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}
open Program.StreamingReady Pipeline
open Inhibit (Board endTX fetched)
open Skew (Line)
open Cadence (Sample)

variable {a r : Nat} {p q : Program} {h : Execution a p} {rx : Execution r q}
  {policy : Line} {b : Board a ι} [DecidableEq ι]

structure Fixture (b : Board a ι) (g : List ι) (h : Execution a p) (rx : Execution r q)
    (policy : Line) (t : Nat) (w : List (Action ι)) : Prop where
  ready : Duplex.Given b g t w
  clear : Duplex.Clear b g (stop t w.length) w.length
  still : Duplex.Still b g (stop t w.length) w.length
  clock : Duplex.CounterAt b g h (fun _ => full) t w
  table : Duplex.Policy h rx t w.length policy

/-- n includes the attendance slot, but excludes the final blank.
The public list excludes both, and receipt indices count attendance as zero. -/
structure Report (b : Board a ι) (g : List ι) (rx : Execution r q)
    (policy : Line) (t n m : Nat) (record : List Pair) (receipt : ι → Nat) : Prop where
  wire : Duplex.observed b g t (n+1) = hello :: record ++ [empty]
  localDate : ∀ i ∈ g, fetched (b.d i) (endTX (stop t n) n + receipt i*12 + 4)
  policyBit : Sample rx (t+1) (stamp t n m) (policy m)

theorem read (pos : g ≠ []) (sub : xs ⊆ g) (renew : held w)
    (z : Fixture b g h rx policy t (load xs::w)) :
    Report b g rx policy t (w.length+1) (pairs w xs) (log w xs) (date w xs) := by
  obtain ⟨pins,clocks,bit⟩ :=
    Duplex.physical z.ready z.clear z.still z.clock z.table
  rw [measure pos sub renew] at bit
  rw [signal pos sub renew] at pins
  refine ⟨pins,?_,bit⟩
  intro i key
  have c := credit pos sub renew key
  have eq : date w xs i = w.length+1 - (play g Duplex.initial (load xs::w)).detectorHits i := by omega
  rw [eq]
  exact clocks.detectors i key

end Pinwheel.Collective.Cancel
