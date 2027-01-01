import Pinwheel.Collective.CheckpointExport

/-! Reuse changes each of the two charges by a known amount. -/
namespace Pinwheel.Collective.Checkpoint

open Standings (Field Member)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play empty)

variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {p a : Field ι}
  {ps : List (Field ι)} {w : List (Action ι)}

def extraR (a : Field ι) (ps : List (Field ι)) (i : ι) := if a i then times ps i else 0

def extraD (a : Field ι) (ps : List (Field ι)) (i : ι) := if a i then 0 else ps.length

theorem relay : (play g s (ps.map announce)).relayHits = extraR (awake s) ps := by
  induction ps generalizing s
  · funext j
    simp [play,extraR,times]
  rename_i p ps ih
  funext j
  simp only [List.map_cons,play,Duplex.payR,offerBack,ih,preserve]
  by_cases a : awake s j = true <;> by_cases b : p j = true <;>
    simp [a,b,extraR,times,Nat.add_comm]

theorem detector : (play g s (ps.map announce)).detectorHits = extraD (awake s) ps := by
  induction ps generalizing s
  · funext j
    simp [play,extraD]
  rename_i p ps ih
  funext j
  have h : off (next g (announce p) s j) = !awake s j := by
    rw [←preserve (g:=g) (p:=p)]
    simp [awake]
  simp only [List.map_cons,play,Duplex.payD,ih,preserve,h]
  by_cases a : awake s j = true <;> simp [a,extraD,Nat.add_comm]

def extend (w : List (Action ι)) (ps : List (Field ι)) := w ++ ps.map announce

def suffix (g : List ι) (x : Duplex.Summary ι) (ps : List (Field ι)) :=
  ps.map (sound g (awake x.finish))

theorem combined :
    let x := play g initial w
    let y := play g initial (extend w ps)
    let live := awake x.finish
    awake y.finish = live ∧ y.words = x.words ++ suffix g x ps ∧
    y.relayHits = Inhibit.plus x.relayHits (extraR live ps) ∧
    y.detectorHits = Inhibit.plus x.detectorHits (extraD live ps) := by
  simp [extend,Duplex.concat,Duplex.chain,suffix,stays,hear,relay,detector]

end Pinwheel.Collective.Checkpoint
