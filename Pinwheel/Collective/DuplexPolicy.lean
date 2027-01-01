import Pinwheel.Collective.DuplexAddress
import Pinwheel.Collective.CadenceBoard

/-! The final marker selects an arbitrary policy bit, allowing separate one-tick variations in marker and table paths. -/
namespace Pinwheel.Collective.Duplex

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (relay detector Letter out sense slot Board Group Counter plus reserve fixed bus)

variable {ι : Type} {a t n j : Nat} {b : Board a ι} {g : Group ι} {i : ι}
  {s : States ι} {u : Action ι} {r d : Counter ι} {w v : List (Action ι)}
  {p : Program} {h : Execution a p} {mask : Nat → Pair} {xs : List Pair}

open Skew (Lag Line)
open Cadence (Sample Stable)
open Allocation (quietPin)

variable {a' : Nat} {p' : Program} {rx : Execution a' p'} {policy : Line}

/-- Place one policy bit at each possible edge, repeated on that tick and the next two.
Only the two links to the RX may slip. -/
structure Policy (h : Execution a p) (rx : Execution a' p') (t n : Nat) (policy : Line) : Prop where
  stable : Stable h (t+2) (stamp t n n)
  request : Address.RequestAt false rx (t+1)
  table : ∃ (x : Line) (clock data : Lag),
    (∀ m ≤ n, ∀ j, stamp t n m ≤ j → j ≤ stamp t n m+2 → (x j ↔ policy m)) ∧
    Team.Linked rx (data.sees x) (quietPin h 1 clock) (t+3)

theorem Policy.read (q : Policy h rx t n policy) {m : Nat} (fit : m ≤ n)
    (edge : Cadence.Edge h (t+2) (stamp t n m)) :
    Sample rx (t+1) (stamp t n m) (policy m) := by
  obtain ⟨x,clock,data,words,link⟩ := q.table
  have stays := q.stable.short (show stamp t n m ≤ stamp t n n by unfold stamp; omega)
  have le : t+1+2 ≤ stamp t n m+1 := by unfold stamp stop; omega
  have pin := Cadence.arrow edge stays clock (t:=t+1+2) (Nat.le_refl _) le
  apply Cadence.receive q.request link le pin
  intro i lo hi
  have := data.prior i
  have := data.now i
  exact words m fit (data.tick i) (by omega) (by omega)

theorem physical (z : Given b g t w)
    (clear : Clear b g (stop t w.length) w.length)
    (still : Still b g (stop t w.length) w.length)
    (conf : CounterAt b g h mask t w) (q : Policy h rx t w.length policy) :
    let x := play g initial w
    let m := total mask t x.words
    observed b g t (w.length+1) = x.words++[empty] ∧
    Inhibit.Dates b g (stop t w.length) w.length x.relayHits x.detectorHits ∧
    Sample rx (t+1) (stamp t w.length m) (policy m) := by
  obtain ⟨_,obs,dates⟩ := program z clear
  obtain ⟨fit,marker⟩ := conf.edge z clear still
  exact ⟨obs,dates,q.read fit marker⟩

end Pinwheel.Collective.Duplex
