import Pinwheel.Collective.AllocationTail

/-! The first denied request has a timestamp. If there is none,
the same timestamp measures cumulative unused capacity. -/
namespace Pinwheel.Collective.Allocation

open Classical Ordinal
open Options (hits)
variable {n m j k i g c r t h : Nat} {x y z w : Stream} {b : Bid}

structure Report (b : Bid) (x : Stream) (n g j : Nat) : Prop where
  earlier : ∀ i, i < n → i < j → b.ask x i → b.win x i
  denied : j < n → b.ask x j ∧ ¬b.win x j ∧ hits (b.win x) n = b.cap
  later : n ≤ j → j = n+g+short b x n

theorem Tail.report (tail : Tail n g x) (want : Tail n 0 b.wants)
    (hit : At (b.ask x) (b.cap+1) j) : Report b x n g j := by
  obtain ⟨yes,eq⟩ := hit
  constructor
  · intro i _ lt ok
    have prev := more (b.ask x) (show i+1 ≤ j from lt)
    rw [hits,Pooling.bit,if_pos ok] at prev
    exact ⟨ok,by omega⟩
  · intro lt
    have prev := more (b.ask x) (Nat.le_of_lt lt)
    refine ⟨yes,fun win => ?_,?_⟩
    · have := win.2
      omega
    rw [Bid.win,taken]
    omega
  intro le
  have openAt := ((tail.ask want) j le).mp yes
  rw [(tail.ask want).count le] at eq
  rw [short.eq]
  omega

theorem Tail.credit (tail : Tail n g x) (want : Tail n 0 b.wants) :
    ∃ j, j ≤ endRow x n g + b.cap ∧ At (b.ask x) (b.cap+1) j := by
  by_cases ok : b.cap+1 ≤ hits (b.ask x) n
  · obtain ⟨j,lt,hit⟩ := reach (Nat.zero_lt_succ _) ok
    exact ⟨j,by unfold endRow; omega,hit⟩
  have dummy := tail.ask want
  refine ⟨n+g+short b x n,?_,(dummy _ (by omega)).mpr (by omega),?_⟩
  · unfold endRow short
    omega
  rw [dummy.count (by omega),short.eq]
  omega

end Pinwheel.Collective.Allocation
