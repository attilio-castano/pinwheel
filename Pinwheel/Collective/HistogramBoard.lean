import Pinwheel.Collective.HistogramPool

/-! Resolve every data clock, the boundary on the last slot and
the change of use of the reader pins on the very same nets. -/
namespace Pinwheel.Collective.Histogram

open Program.StreamingReady Pipeline
open Feedback.PairClock (pack)

variable {a t f i u c e q l r : Nat} {p d z : Program}
  {h : Execution a p} {k : Execution a d} {s : Execution a z}
variable {n : Nat} {σ : Skew} {x : Slot} {xs : List Slot} {v : BitVec 2} {u₁ u₂ : List Bool}
variable {right last bit : Bool} {δ j : Nat} {bs : List Bool}
variable {voter : Voter a}
variable {I J : Type} {party : I → Voter a} {others : J → Voter a}

structure Board (party : I → Voter a) (v : Voter a) (others : J → Voter a)
    (h : Execution a p) (k : Execution a d) (f t n : Nat) (σ : Skew) (xs : List Slot) : Prop where
  size : Scale n
  nonempty : 0 < xs.length
  left : Pool party false f t n σ xs
  right : Pool (leading v others) true f t n σ xs
  endA : ∀ m, Finishes (party m) t n
  endB : ∀ m, Finishes (others m) t n
  rowC : v.program.fetch 1 = some (.driveWait holdB askC)
  rowE : v.program.fetch 2 = some (.driveWait holdA askE)
  halt : v.program.fetch 3 = some .halt
  markers : ∀ i, t ≤ i → (v.run.input i).rawInputs = pack (!marker h i) (!marker k i)
  one : Counter h 1 f (creditC n xs.length)
  two : Counter k 2 f (creditE n xs.length)
  nets : ∀ i, f+2 ≤ i → ∃ α β : Bool, (α = true ↔ ∀ m, (party m).openAt i = true) ∧
    (β = true ↔ ∀ m, (others m).openAt i = true) ∧
    (h.input i).rawInputs = bus (v.run.state i).pins α β ∧
    (k.input i).rawInputs = (h.input i).rawInputs

variable (b : Board party voter others h k f t n σ xs)

include b in
theorem Board.row (hj : j < xs.length) (hi : i < period n) :
    (h.input (t + period n*j + i)).rawInputs =
        pack (wireA n σ xs[j] i) (wireB n σ xs[j] i) ∧
    (k.input (t + period n*j + i)).rawInputs = (h.input (t + period n*j + i)).rawInputs := by
  have := (b.right.delivery none).lead
  obtain ⟨α,β,one,two,input,pair⟩ := b.nets (t+period n*j+i) (by omega)
  have free : (voter.run.state (t+period n*j+i)).pins.enabled[2] = false :=
    (((b.right.posts none).sent b.size).pulse j (by rw [b.right.length]; exact hj) i hi).2.1
  refine ⟨?_,pair⟩
  rw [input,bus,free]
  congr 1
  · rw [Bool.not_false,Bool.and_true]
    exact Bool.eq_iff_iff.mpr (one.trans (b.left.resolved b.size hj hi))
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,two]
  refine Iff.trans ?_ (b.right.resolved b.size hj hi)
  constructor
  · rintro ⟨all,v⟩ m
    cases m
    · exact v
    exact all _
  intro all
  exact ⟨fun m => all (some m),all none⟩

theorem waveOf (f : ∀ j, ∀ hj : j < xs.length, ∀ i, i < period n →
    (h.input (t + period n*j + i)).rawInputs = pack (wireA n σ xs[j] i) (wireB n σ xs[j] i) ∧
    (k.input (t + period n*j + i)).rawInputs = (h.input (t + period n*j + i)).rawInputs) :
    Wave h k n σ t xs := by
  induction xs generalizing t
  · trivial
  rename_i x xs ih
  refine ⟨fun i hi => ?_,ih ?_⟩
  · simpa using! f 0 (by simp) i hi
  intro j hj i hi
  simpa [Nat.mul_succ,Nat.add_comm (period n*j),Nat.add_assoc] using!
    f (j+1) (by simpa using hj) i hi

include b in
theorem Board.tail :
    Tail h k voter.run (origin t n xs.length) (voter.stop t n - 1) σ.a₁ := by
  have vote : Posting voter true t n := b.right.posts none
  have sent := vote.sent b.size
  have len : voter.bits.length = xs.length := b.right.length none
  have lag := vote.lag
  have head : 4 ≤ period n * xs.length := Nat.le_trans
    (show 4 ≤ period n by have := b.size.1; unfold period; omega)
    (Nat.le_mul_of_pos_right _ b.nonempty)
  have bound : t+4 ≤ origin t n xs.length := Nat.add_le_add_left head t
  have time : voter.stop t n + 1 = origin t n xs.length + voter.lag := by
    rw [Voter.stop,len]
    omega
  refine ⟨σ.a,by omega,by omega,?_,b.rowC,b.rowE,b.halt,?_,?_,?_⟩
  · rw [show voter.stop t n - 1 + 1 = voter.stop t n by omega]
    exact sent.cut
  · intro i lo hi
    rw [show i = voter.stop t n by omega]
    exact sent.parked
  · exact fun i lo => b.markers i (by omega)
  intro i lo
  have := (b.right.delivery none).lead
  obtain ⟨α,β,one,two,input,pair⟩ := b.nets i (by omega)
  refine ⟨β,fun hi => two.mpr (b.right.finishB b.size b.endB hi),?_,pair⟩
  have first := one.trans (b.left.finished b.size b.endA lo)
  rw [input,Bool.eq_iff_iff.mpr (first.trans (decide_eq_true_iff).symm)]

include b in
theorem Board.before (lo : f+2 ≤ i) (hi : i < t) :
    (meter 1).matchAt h i = false ∧ (meter 2).matchAt k i = false := by
  obtain ⟨α,β,one,_,input,pair⟩ := b.nets i lo
  obtain ⟨m,_⟩ := b.left.early
  have a := ((b.left.delivery m).parked lo (by omega)).2
  have reader : Delivery voter true f t n := b.right.delivery none
  have hold := (reader.parked lo (by omega)).2
  have off : α = false := by
    cases α
    · rfl
    have active := one.mp rfl m
    rw [Voter.openAt,a,(parkClosed false).2.2] at active
    contradiction
  rw [Cycle.Profile.matchAt,Cycle.Profile.matchAt,pair,input,bus,hold,off,
    (exclusive _ _).1,(exclusive _ _).2]
  simp [park,holdB]

include b in
theorem Board.run : Run h k voter.run t (voter.stop t n - 1) n σ xs := by
  have lead : f+2 ≤ t := by have := (b.right.delivery none).lead; omega
  refine ⟨b.size.1,b.nonempty,b.one.cfg,b.two.cfg,?_,?_,waveOf (fun _ hj _ hi => b.row hj hi),b.tail⟩
  · exact b.one.live (Nat.succ_pos _) lead (fun _ lo hi => (b.before lo hi).1)
  exact b.two.live (Nat.succ_pos _) lead (fun _ lo hi => (b.before lo hi).2)

theorem Board.full (board : Board party voter others h k f t 32 σ xs)
    (le : xs.length ≤ 1985) :
    creditC 32 xs.length ≤ 65535 ∧ creditE 32 xs.length ≤ 65535 ∧
      ∃ c e, Answer h k voter.run c e ∧ e+4 ≤ deadline t 32 xs.length ∧
        read 32 xs.length 4 (origin t 32 xs.length) c e = bins xs := by
  exact board.run.full le

end Pinwheel.Collective.Histogram
