import Pinwheel.Collective.CancelPartners

/-! A common wire for an ordered maximal matching, one receipt per device and a policy of the final count. -/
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
  {policy : Line} {b : Board a ι} [DecidableEq ι] {bs : List (Bid ι)}

theorem matching (pos : g ≠ []) (sub : xs ⊆ g) (nod : xs.Nodup)
    (z : Fixture b g h rx policy t (load xs::queue bs)) :
    let d := ticket bs xs
    Report b g rx policy t (bs.length+1) (agreements bs xs) (log (queue bs) xs) d ∧
    Verdict bs xs d ∧
    (left bs xs).length + 2 * agreements bs xs = xs.length ∧
    (∀ e ∈ bs, e.both (left bs xs) = false) ∧
    ∀ i j, i ≠ j → (partners bs xs i j ↔ 0 < d i ∧ d i ≤ bs.length ∧ d i = d j) := by
  have y := read pos sub (queue_dual bs).held z
  rw [queue_log,show (queue bs).length = bs.length by simp [queue]] at y
  have v := receipt bs xs
  exact ⟨y,v,queue_size bs nod,fun e a => maximal e a xs,fun _ _ d => v.pair d⟩

end Pinwheel.Collective.Cancel
