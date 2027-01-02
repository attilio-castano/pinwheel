import Pinwheel.Collective.CancelQueue

/-! Every intermediate receipt index belongs exactly to the two endpoints of the accepted offer there. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable [DecidableEq ι] {e : Bid ι} {bs cs ds : List (Bid ι)}

def ticket (bs : List (Bid ι)) (xs : List ι) := date (queue bs) xs

structure Verdict (bs : List (Bid ι)) (xs : List ι) (d : ι → Nat) : Prop where
  away : ∀ i, d i = 0 ↔ i ∉ xs
  unused : ∀ i, d i = bs.length+1 ↔ i ∈ left bs xs
  offer : ∀ pre e post, bs = pre ++ e::post → ∀ i, d i = pre.length+1 ↔
    e.both (left pre xs) = true ∧ (i = e.l ∨ i = e.r)

theorem Bid.matched (e : Bid ι) (i : ι) (xs : List ι) :
    (i ∈ xs ∧ i ∉ stage e.op xs) ↔ e.both xs = true ∧ (i = e.l ∨ i = e.r) := by
  rw [Bid.progress,Bid.leave]
  split
  · rename_i h
    have := Bid.ready.mp h
    rw [trims]
    grind
  grind

theorem receipt (bs : List (Bid ι)) (xs : List ι) : Verdict bs xs (ticket bs xs) := by
  constructor
  · intro i
    simp [ticket,date]
  · intro i
    rw [←queue_run]
    simpa [ticket,queue] using validDate (w:=queue bs) (xs:=xs) i
  rintro pre e post rfl i
  have a := acceptedAt (queue pre) e.op (queue post) xs i
  rw [Bid.matched,queue_run] at a
  simpa [ticket,queue] using a

theorem fixedBoth (cs ds : List (Bid ι)) (e : Bid ι) (xs : List ι) :
    let d := ticket (cs++e::ds) xs
    (d e.l = cs.length+1 ↔ e.both (left cs xs) = true) ∧
    (d e.r = cs.length+1 ↔ e.both (left cs xs) = true) := by
  dsimp only
  have h := (receipt (cs++e::ds) xs).offer cs e ds rfl
  simp [h]

end Pinwheel.Collective.Cancel
