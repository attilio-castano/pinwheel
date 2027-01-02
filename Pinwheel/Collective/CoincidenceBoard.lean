import Pinwheel.Collective.CoincidenceMask

/-! An arbitrary prefix and two-sided queries share a single upload, policy and rate pair. -/
namespace Pinwheel.Collective.Coincidence

open Standings (Field Member)
open Duplex (Pair Offer Action play initial full empty next vote off offers States)
open Checkpoint (awake)
variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {a p c o : Field ι} {w : List (Action ι)}
variable {q : Poll ι} {qs : List (Poll ι)}
open Duplex (total meets)
open Standings (timed selectAt)
variable {t : Nat} {mask : Nat → Pair} {ws : List Pair}
open Program.StreamingReady Pipeline
open Duplex (stop stamp observed)
open Inhibit (Board)
variable {depth height : Nat} {b0 : Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}

structure Joined (b : Board depth ι) (g : List ι) (meter : Execution depth prog)
    (rx : Execution height readout) (policy : Skew.Line) (t : Nat)
    (w : List (Action ι)) (qs : List (Poll ι)) : Prop where
  ready : Duplex.Given b g t (extend w qs)
  clear : Duplex.Clear b g (stop t (w.length+qs.length)) (w.length+qs.length)
  still : Duplex.Still b g (stop t (w.length+qs.length)) (w.length+qs.length)
  measure : Duplex.CounterAt b g meter (readMask t w.length qs) t (extend w qs)
  query : Duplex.Policy meter rx t (w.length+qs.length) policy

def Output (b : Board depth ι) (g : List ι)
    (rx : Execution height readout) (policy : Skew.Line) (t : Nat)
    (w : List (Action ι)) (qs : List (Poll ι)) (k : Nat) :=
  let x := play g initial w
  let a := awake x.finish
  let n := w.length+qs.length
  let m := w.length+k
  observed b g t (n+1) = (x.words ++ qs.map (both g a)) ++ [empty] ∧
  Inhibit.Dates b g (stop t n) n (Inhibit.plus x.relayHits (extraR a qs))
    (Inhibit.plus x.detectorHits (extraD a qs)) ∧
  Cadence.Sample rx (t+1) (stamp t n m) (policy m)

theorem physical (z : Joined b0 g meter rx policy t w qs) :
    Output b0 g rx policy t w qs (active g (awake (play g initial w).finish) qs) := by
  have l : (extend w qs).length = w.length+qs.length := by simp [extend]
  obtain ⟨go,c,s,m,q⟩ := z
  rw [←l] at c s q
  obtain ⟨obs,dates,sample⟩ := Duplex.physical go c s m q
  obtain ⟨_,v,r,d⟩ := result (g:=g) (w:=w) (qs:=qs)
  rw [l,v] at obs
  rw [l,r,d] at dates
  rw [l,address] at sample
  exact ⟨obs,dates,sample⟩

end Pinwheel.Collective.Coincidence
