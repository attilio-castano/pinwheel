import Pinwheel.Collective.AllocationLedger

/-! The input of a stage consists of a real prefix followed by g
unavailable dummy slots and then only available dummy slots. -/
namespace Pinwheel.Collective.Allocation

open Classical Ordinal
open Options (hits)
variable {n m j k i g c r t h : Nat} {x y z w : Stream} {b : Bid}

def Tail (n g : Nat) (x : Stream) :=
  ∀ j, n ≤ j → (x j ↔ n+g ≤ j)

noncomputable def short (b : Bid) (x : Stream) (n : Nat) :=
  b.cap - hits (b.win x) n

noncomputable def endRow (x : Stream) (n g : Nat) :=
  n+g+(n - hits x n)

theorem Tail.count (tail : Tail n g x) (le : n ≤ j) :
    hits x j = hits x n + (j-(n+g)) := by
  induction le
  · omega
  rename_i j le ih
  rw [hits,ih,Pooling.bit,propext (tail j le)]
  split <;> omega

theorem Tail.ask (tail : Tail n g x) (want : Tail n 0 b.wants) :
    Tail n g (b.ask x) := by
  intro j le
  simp [Bid.ask,tail j le,want j le,le]

theorem short.eq : short b x n = b.cap - hits (b.ask x) n := by
  rw [short,Bid.win,taken]
  omega

theorem Tail.pass (tail : Tail n g x) (want : Tail n 0 b.wants) :
    Tail n (g+short b x n) (b.out x) := by
  intro j le
  have ok := tail.ask want
  rw [Bid.out,remove,Bid.win,take,tail j le,ok j le,ok.count le,short.eq]
  omega

theorem Tail.terminal (tail : Tail n g x) :
    At x (n+1) (endRow x n g) := by
  have upper := countBound x n
  unfold endRow
  constructor
  · exact (tail _ (by omega)).mpr (by omega)
  rw [tail.count (by omega)]
  omega

theorem Tail.saturated (tail : Tail n g x) (over : n < hits x j) : x j := by
  have le := countBound x j
  have bound := countBound x n
  have sum := tail.count (show n ≤ j by omega)
  exact (tail j (by omega)).mpr (by omega)

theorem conservation (x : Stream) (b : Bid) (n g : Nat) :
    endRow (b.out x) n (g+short b x n) = endRow x n g + b.cap := by
  have q := balance b x n
  have bound := countBound x n
  have win : hits (b.win x) n ≤ b.cap := by
    rw [Bid.win,taken]
    exact Nat.min_le_left _ _
  unfold endRow short
  omega

end Pinwheel.Collective.Allocation
