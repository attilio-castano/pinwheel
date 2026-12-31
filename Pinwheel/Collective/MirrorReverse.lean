import Pinwheel.Collective.MirrorMask
import Pinwheel.Collective.HallSeries

/-! Time reversal by a count. Include the terminal slot and force
activity from N+1 on. K = k+1 is the number of timer credits. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}

def force (n k j : Nat) := j < n+1 ∨ n+1+(k+1) ≤ j
def active (n k u j : Nat) := ¬ (u < j ∧ force n k j)
def block (n e w j : Nat) := e ≤ j ∧ (j < w ∨ n+1 ≤ j)
def free (n e w s j : Nat) := s ≤ j ∧ ¬ Allocation.take n (block n e w) j

theorem active_count (le : i ≤ n+1+(k+1)) :
    hits (active n k u) i = min i (min n u + 1) + (i-(n+1)) := by
  induction i
  · simp [hits]
  rename_i i ih
  rw [hits,ih (by omega),Pooling.bit]
  unfold active force
  split <;> omega

theorem reverse (pad : n ≤ k) : At (active n k u) (k+1) (k+(n-u)) := by
  constructor
  · unfold active force
    omega
  rw [active_count (by omega)]
  omega

theorem block_count (bound : w ≤ n) (fit : e ≤ w) :
    hits (block n e w) i = (min i w-e)+(i-(n+1)) := by
  induction i
  · simp [hits]
  rename_i i ih
  rw [hits,ih,Pooling.bit]
  unfold block
  split <;> omega

theorem drain (bound : w ≤ n) (fit : e ≤ w) :
    At (block n e w) (n+1) (2*n+1-(w-e)) := by
  constructor
  · unfold block
    omega
  rw [block_count bound fit]
  omega

theorem early (bound : w ≤ n) (fit : e ≤ w) (le : i ≤ n) :
    free n e w s i ↔ s ≤ i ∧ ¬(e ≤ i ∧ i < w) := by
  rw [free,Allocation.take,block_count bound fit]
  unfold block
  omega

theorem first (yes : z j) (no : ∀ i, i < j → ¬ z i) : At z 1 j := by
  have ok : hits z j = hits (Hall.both z (fun _ => False)) j :=
    same (fun i lt => iff_of_false (no i lt) And.right)
  exact ⟨yes,by rw [ok,Hall.empty]⟩

theorem depart (bound : w ≤ n) (fit : e ≤ w) (slot : s ≤ n) :
    At (free n e w s) 1 (Hall.hold e w s) := by
  have out : Hall.hold e w s ≤ n := by unfold Hall.hold; split <;> omega
  apply first
  · rw [early bound fit out]
    unfold Hall.hold
    split <;> omega
  intro i lt
  rw [early bound fit (by omega)]
  unfold Hall.hold at lt
  split at lt <;> omega

end Pinwheel.Collective.Mirror
