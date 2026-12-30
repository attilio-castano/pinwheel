import Pinwheel.Collective.OrdinalStamp

/-! Each requester first tests compatibility, then takes a prefix of
those events. The unused stream is the input to the next requester. -/
namespace Pinwheel.Collective.Allocation

open Classical Ordinal
open Options (hits)

abbrev Stream := Nat → Prop

structure Bid where
  wants : Stream
  cap : Nat

def take (c : Nat) (z : Stream) (j : Nat) := z j ∧ hits z j < c
def remove (x y : Stream) (j : Nat) := x j ∧ ¬y j
def clip (n : Nat) (a : Stream) (j : Nat) := j < n ∧ a j

def Bid.ask (b : Bid) (x : Stream) (j : Nat) := x j ∧ b.wants j
def Bid.win (b : Bid) (x : Stream) := take b.cap (b.ask x)
def Bid.out (b : Bid) (x : Stream) := remove x (b.win x)

variable {n m j k i g c r t h : Nat} {x y z w : Stream} {b : Bid}

theorem taken (c : Nat) (z : Stream) (j : Nat) : hits (take c z) j = min c (hits z j) := by
  induction j
  · simp [hits]
  rename_i j ih
  rw [hits,ih,hits]
  simp only [take,Pooling.bit]
  grind

theorem balance (b : Bid) (x : Stream) (j : Nat) :
    hits (b.out x) j + hits (b.win x) j = hits x j := by
  induction j
  · simp [hits]
  rename_i j ih
  rw [hits,hits,hits]
  have sub : b.win x j → x j := fun on => on.1.1
  simp only [Bid.out,remove,Pooling.bit] at ih ⊢
  grind

theorem same (eq : ∀ i, i < n → (x i ↔ y i)) : hits x n = hits y n := by
  induction n
  · rfl
  rename_i n ih
  rw [hits,hits,ih (fun _ lt => eq _ (by omega)),propext (eq _ (Nat.lt_succ_self _))]

theorem clipped (x : Stream) (le : j ≤ n) : hits (clip n x) j = hits x j := by
  exact same (fun i lt => and_iff_right (Nat.lt_of_lt_of_le lt le))

end Pinwheel.Collective.Allocation
