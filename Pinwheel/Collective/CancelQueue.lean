import Pinwheel.Collective.CancelBid

/-! Greedy matching over any ordered proposals, including rejected and repeated offers. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable [DecidableEq ι] {e : Bid ι} {bs cs ds : List (Bid ι)}

def queue (bs : List (Bid ι)) := bs.map Bid.op

def left : List (Bid ι) → List ι → List ι
  | [],xs => xs
  | e::bs,xs => left bs (e.leave xs)

def agreements : List (Bid ι) → List ι → Nat
  | [],_ => 0
  | e::bs,xs => (e.both xs).toNat + agreements bs (e.leave xs)

theorem queue_dual (bs : List (Bid ι)) : duels (queue bs) := by
  intro u m
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
  exact ⟨_,rfl⟩

theorem queue_run (bs : List (Bid ι)) (xs : List ι) :
    run (queue bs) xs = left bs xs := by
  induction bs generalizing xs
  · rfl
  rename_i e bs ih
  change run (e.op :: queue bs) xs = _
  rw [run,Bid.progress,ih,left]

theorem queue_log (bs : List (Bid ι)) (xs : List ι) :
    pairs (queue bs) xs = agreements bs xs := by
  induction bs generalizing xs
  · rfl
  rename_i e bs ih
  change pairs (e.op :: queue bs) xs = _
  rw [one,Bid.test,Bid.progress,ih,agreements]

theorem queue_narrow (bs : List (Bid ι)) (xs : List ι) : narrow (queue bs) xs := by
  induction bs generalizing xs
  · trivial
  rename_i e bs ih
  refine ⟨?_,ih _⟩
  cases h : e.both xs
  · exact .inl (Bid.pass h)
  exact .inr ⟨_,_,Bid.agree h⟩

theorem queue_size (bs : List (Bid ι)) (nod : xs.Nodup) :
    (left bs xs).length + 2 * agreements bs xs = xs.length := by
  rw [←queue_run,←queue_log]
  exact conservation (queue_dual bs) (queue_narrow bs xs) nod

theorem maximal (e : Bid ι) (m : e ∈ bs) (xs : List ι) : e.both (left bs xs) = false := by
  rw [←queue_run,←Bid.test]
  have q := stable (queue bs) xs _ (List.mem_map.mpr ⟨e,m,rfl⟩)
  exact Bool.eq_false_iff.mpr (fun h => (accepted _ _).mp h q)

end Pinwheel.Collective.Cancel
