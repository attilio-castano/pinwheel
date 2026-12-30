import Pinwheel.Collective.FormulaClasses

/-! Iterated parity differences at powers of two read just the endpoints.
A count predicate can have arbitrary values between those endpoints. -/
namespace Pinwheel.Collective.Quota

open Classical Conversation Crossing Formula

variable {X A : Type} {n m k r d : Nat} {q : Nat → Bool}

def diff (q : Nat → Bool) := fun i => q i ^^ q (i+1)

def iter : Nat → (Nat → Bool) → Nat → Bool
  | 0, q => q
  | n+1, q => iter n (diff q)

def side (s : Bool) (q : Nat → Bool) := fun i => q i == s

theorem iter.plus (n m : Nat) (q : Nat → Bool) :
    iter (n+m) q = iter n (iter m q) := by
  induction m generalizing q
  · rfl
  rename_i m ih
  rw [Nat.add_succ,iter,ih,iter.eq_2]

theorem cancel (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem iter.power (d : Nat) (q : Nat → Bool) (i : Nat) :
    iter (2^d) q i = (q i ^^ q (i+2^d)) := by
  induction d generalizing q i
  · rfl
  rename_i d ih
  rw [Nat.pow_succ,Nat.mul_two,plus,ih,ih,ih,←Nat.add_assoc]
  exact cancel _ _ _

theorem iter.ends (s : Bool) (different : q 0 ≠ q (2^d)) :
    iter (2^d) (side s q) 0 = true := by
  rw [power,Nat.zero_add]
  unfold side
  cases s <;> cases a : q 0 <;> cases b : q (2^d) <;> simp_all

end Pinwheel.Collective.Quota
