import Pinwheel.Collective.CoincidencePoll

/-! Surcharges on each side and the combined reading. -/
namespace Pinwheel.Collective.Coincidence

open Standings (Field Member)
open Duplex (Pair Offer Action play initial full empty next vote off offers States)
open Checkpoint (awake)
variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {a p c o : Field ι} {w : List (Action ι)}
variable {q : Poll ι} {qs : List (Poll ι)}

def extend (w : List (Action ι)) (qs : List (Poll ι)) := w ++ qs.map ask

def extraR (a : Field ι) (qs : List (Poll ι)) (i : ι) := if a i then uses qs i else 0

def extraD (a : Field ι) (qs : List (Poll ι)) (i : ι) := if a i then 0 else qs.length

theorem relay : (play g s (qs.map ask)).relayHits = extraR (awake s) qs := by
  induction qs generalizing s
  · funext j
    simp [play,extraR,uses]
  rename_i p ps ih
  funext j
  simp only [List.map_cons,play,Duplex.payR,paid,ih,fixed]
  by_cases a : awake s j = true <;> by_cases b : (p.who j != .silent) = true <;>
    simp [a,b,extraR,uses,Nat.add_comm]

theorem detector : (play g s (qs.map ask)).detectorHits = extraD (awake s) qs := by
  induction qs generalizing s
  · funext j
    simp [play,extraD]
  rename_i p ps ih
  funext j
  have h : off (next g (ask p) s j) = !awake s j := by
    rw [←fixed (g:=g) (q:=p)]
    simp [awake]
  simp only [List.map_cons,play,Duplex.payD,ih,fixed,h]
  by_cases a : awake s j = true <;> simp [a,extraD,Nat.add_comm]

theorem result :
    let x := play g initial w
    let y := play g initial (extend w qs)
    let live := awake x.finish
    awake y.finish = live ∧ y.words = x.words ++ qs.map (both g live) ∧
    y.relayHits = Inhibit.plus x.relayHits (extraR live qs) ∧
    y.detectorHits = Inhibit.plus x.detectorHits (extraD live qs) := by
  simp [extend,Duplex.concat,Duplex.chain,summary.1,summary.2,relay,detector]

end Pinwheel.Collective.Coincidence
