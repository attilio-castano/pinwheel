import Pinwheel.Collective.CancelProbe

/-! The wire returns parity, RX reads a function of the pair count, and the latest detector certifies the surviving name. -/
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

theorem last (w : List (Action ι)) (xs : List ι) (i : ι) :
    date (query w) xs i = w.length+2 ↔ i ∈ run w xs := by
  have c := validDate (xs:=xs) (w:=query w) i
  rw [retained] at c
  simpa [query] using c

theorem acceptedAt (w : List (Action ι)) (u : Action ι) (v : List (Action ι)) (xs : List ι)
    (i : ι) : date (w++u::v) xs i = w.length+1 ↔ i ∈ run w xs ∧ i ∉ stage u (run w xs) := by
  rw [date]
  split
  · rename_i m
    simpa using loss m w u v
  rename_i m
  simp [show i ∉ run w xs from fun a => m (inside w xs a)]

theorem attendance (pos : g ≠ []) (sub : xs ⊆ g) (nod : xs.Nodup) (d : duels w)
    (ok : Small w g) (z : Fixture b g h rx policy t (load xs::query w)) :
    Report b g rx policy t (w.length+2) (xs.length/2)
      (log w xs ++ [odd xs.length]) (date (query w) xs) ∧
    (run w xs).length = xs.length % 2 ∧
    ∀ i, date (query w) xs i = w.length+2 ↔ i ∈ run w xs := by
  have l := ok.restrict sub
  have r := read pos sub d.query.held z
  rw [l.address nod d,l.readout nod] at r
  have n : (query w).length = w.length+1 := by simp [query]
  rw [n] at r
  exact ⟨r,l.count nod,last w xs⟩

end Pinwheel.Collective.Cancel
