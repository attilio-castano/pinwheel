import Pinwheel.Collective.AllocationChain

/-! Global supply from the last forwarding guard. Relative to that
guard's first test, the deadline depends on all the upstream capacities. -/
namespace Pinwheel.Collective.Allocation

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k : Nat}
variable {p : Program} {h : Execution bus p} {g : Nat} {z : Stream}
variable {v : Fin 3} {lag : Lag}
variable {x y a b : Line} {w : Stream} {bid : Bid}
open Alternate (Served Source released high Closed returned)
variable {s : Source bus} {rx : Bool}
open Feedback.PairClock (pack)
variable {node : Node bus} {input : Feed}
variable {xs : List (Entry bus)} {e : Entry bus}

def amount (n credits t i : Nat) := 2*n+credits-position t i

def budget (xs : List (Entry bus)) (n : Nat) :=
  2*n+cost xs+xs.length

theorem Checked.last (checked : Checked n (xs++[e]) z t m g) :
    Alarm e.1.forward.run (t+12*xs.length+6) (endRow z n g + cost (xs++[e])) := by
  induction xs generalizing t m g z
  · simpa [cost] using checked.1.forward
  rename_i a xs ih
  have rest := ih checked.2
  rw [conservation] at rest
  rw [List.cons_append,List.length_cons,cost.cons,
    show t+12*(xs.length+1)+6 = t+12+12*xs.length+6 by omega,←Nat.add_assoc (endRow z n g)]
  exact rest

theorem Checked.supply (checked : Checked n (xs++[e]) z t m 0)
    (edge : Alternate.Edge e.1.forward.run (t+12*xs.length+6) i) :
    amount n (cost (xs++[e])) (t+12*xs.length+6) i = hits z n := by
  rw [amount,(checked.last.read edge).1,endRow]
  have := countBound z n
  omega

theorem Connected.enough (c : Connected n xs input t m) (supply : Holds input t m z)
    (tail : Tail n 0 z) (room : budget xs n ≤ m) : Checked n xs z t m 0 := by
  apply c.check supply tail
  unfold budget at room
  unfold endRow
  omega

theorem tight (xs : List (Entry bus)) (n : Nat) {a : Entry bus}
    (checked : Checked n (xs++[a]) z t m 0)
    (empty : hits z n = 0) :
    Alarm a.1.forward.run (t+12*xs.length+6) (budget (xs++[a]) n - 1 - xs.length) := by
  have last := checked.last
  rw [endRow,empty] at last
  rw [budget,List.length_append,List.length_singleton]
  rwa [show 2*n + cost (xs++[a]) + (xs.length+1) - 1 - xs.length =
    n + 0 + (n-0) + cost (xs++[a]) by omega]

end Pinwheel.Collective.Allocation
