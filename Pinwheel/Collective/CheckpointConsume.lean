import Pinwheel.Collective.CheckpointCount

/-! A public result from a preloaded suffix without observing or reloading any private states. -/
namespace Pinwheel.Collective.Checkpoint

open Standings (Field Member)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play empty)

variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {p a : Field ι}
  {ps : List (Field ι)} {w : List (Action ι)}
open Duplex (total meets)
open Standings (timed selectAt)
variable {t : Nat} {mask : Nat → Pair} {bs : List Bool} {ws : List Pair}
open Program.StreamingReady Pipeline
open Duplex (stop stamp observed)
open Inhibit (Board)
variable {depth height : Nat} {b0 : Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}

structure Connected (b : Board depth ι) (g : List ι) (meter : Execution depth prog)
    (rx : Execution height readout) (policy : Skew.Line) (t : Nat)
    (w : List (Action ι)) (ps : List (Field ι)) : Prop where
  ready : Duplex.Given b g t (extend w ps)
  clear : Duplex.Clear b g (stop t (w.length+ps.length)) (w.length+ps.length)
  still : Duplex.Still b g (stop t (w.length+ps.length)) (w.length+ps.length)
  measure : Duplex.CounterAt b g meter (readMask t w.length ps.length) t (extend w ps)
  query : Duplex.Policy meter rx t (w.length+ps.length) policy

def Consumed (b : Board depth ι) (g : List ι)
    (rx : Execution height readout) (policy : Skew.Line) (t : Nat)
    (w : List (Action ι)) (ps : List (Field ι)) (bs : List Bool) :=
  let x := play g initial w
  let a := awake x.finish
  let n := w.length+ps.length
  let m := w.length+count bs
  observed b g t (n+1) = (x.words ++ echoA bs) ++ [empty] ∧
  Inhibit.Dates b g (stop t n) n (Inhibit.plus x.relayHits (extraR a ps))
    (Inhibit.plus x.detectorHits (extraD a ps)) ∧
  Cadence.Sample rx (t+1) (stamp t n m) (policy m)

theorem consume (z : Connected b0 g meter rx policy t w ps)
    (e : yeses g (awake (play g initial w).finish) ps = bs) :
    Consumed b0 g rx policy t w ps bs := by
  have l : (extend w ps).length = w.length+ps.length := by simp [extend]
  obtain ⟨go,c,s,m,q⟩ := z
  rw [←l] at c s q
  obtain ⟨obs,dates,sample⟩ := Duplex.physical go c s m q
  obtain ⟨_,v,r,d⟩ := combined (g:=g) (w:=w) (ps:=ps)
  rw [rowsOut,e] at v
  rw [l,v] at obs
  rw [l,r,d] at dates
  rw [l,v] at sample
  refine ⟨obs,dates,?_⟩
  have b : bs.length = ps.length := by rw [←e,yeses,List.length_map]
  have h := pricePrefix (bs:=bs) (ws:=(play g initial w).words) (t:=t)
  rw [b,Duplex.size] at h
  rw [h] at sample
  exact sample

end Pinwheel.Collective.Checkpoint
