import Pinwheel.Collective.AllocationClaim

/-! After higher priority awards are removed, missing a compatible
real resource is stable only if the requester already holds a full
quota of earlier resources. Fewer would give a blocking pair. -/
namespace Pinwheel.Collective.Allocation

open Classical Ordinal
open Options (hits)
variable {n m j k i g c r t h : Nat} {x y z w : Stream} {b : Bid}

structure Stable (n : Nat) (b : Bid) (x a : Stream) : Prop where
  valid : ∀ j, a j → j < n ∧ b.ask x j
  quota : hits a n ≤ b.cap
  full : ∀ j, j < n → b.ask x j → ¬a j → hits a j = b.cap

variable {a : Stream}

theorem Stable.rule (s : Stable n b x a) (j : Nat) :
    a j ↔ j < n ∧ b.ask x j ∧ hits a j < b.cap := by
  constructor
  · intro yes
    obtain ⟨lt,on⟩ := s.valid j yes
    have paid := Nat.le_trans (more a lt) s.quota
    rw [hits,Pooling.bit,if_pos yes] at paid
    exact ⟨lt,on,paid⟩
  rintro ⟨lt,on,spare⟩
  exact byContradiction (fun no => (Nat.ne_of_lt spare) (s.full _ lt on no))

theorem Stable.unique (s : Stable n b x a) : a = clip n (b.win x) := by
  funext j
  apply propext
  induction j using Nat.strongRecOn
  rename_i j ih
  rw [s.rule,same ih]
  by_cases le : j < n
  · rw [clipped _ (Nat.le_of_lt le),Bid.win,taken]
    simp only [clip,take]
    grind
  simp [clip,le]

theorem stable (b : Bid) (x : Stream) (n : Nat) :
    Stable n b x (clip n (b.win x)) := by
  refine ⟨fun j yes => ⟨yes.1,yes.2.1⟩,?_,?_⟩
  · rw [clipped _ (Nat.le_refl n),Bid.win,taken]
    exact Nat.min_le_left _ _
  intro j lt on no
  have out : ¬ hits (b.ask x) j < b.cap := fun spare => no ⟨lt,on,spare⟩
  rw [clipped _ (Nat.le_of_lt lt),Bid.win,taken]
  omega

end Pinwheel.Collective.Allocation
