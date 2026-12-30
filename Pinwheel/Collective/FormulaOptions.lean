import Pinwheel.Collective.FormulaDialog

/-! A window is acceptable if each requirement has a waiver or at
least one mutual option. Test existence of any such window. -/
namespace Pinwheel.Collective.Formula

open Classical Conversation Crossing

variable {A B X : Type} {v w : Bool} {n m : Nat}
variable {f : Query A} {g : Query B} {p : Index A} {q : Index B}

abbrev Offer (m : Nat) := Bool × (Fin m → Bool)
abbrev Table (n k m : Nat) := Fin n → Fin k → Offer m

def usable (m : Nat) : Query (Offer m) :=
  fun x y => ¬ (x.1 = true ∧ y.1 = true) ∨ ∃ i, x.2 i = true ∧ y.2 i = true

def available (n k m : Nat) : Query (Table n k m) :=
  fun x y => ∃ j, ∀ b, usable m (x j b) (y j b)

def classes (n k m : Nat) := ((2^m+1)^k-1)^n+1

variable {k : Nat}

theorem option (m : Nat) : Rated (usable m) ⟨true,2^m+1⟩ := by
  have rule := atomic.neg.either (atomic.any m)
  simp [Count.union,Count.negate,Count.product,Count.pos] at rule
  exact rule

theorem windows (n k m : Nat) (pos : 0 < n) :
    Rated (available n k m) ⟨true,classes n k m⟩ := by
  have yes := (option m).unanimous k
  have live := Nat.pow_pos (Nat.succ_pos (2^m)) (n := k)
  have put : Rated (every (usable m) k) ⟨true,(2^m+1)^k-1+1⟩ := by
    rwa [Nat.sub_add_cancel live]
  exact put.anyOn n pos

theorem priced (s : Bool) (pos : 0 < n) (nonempty : 0 < k) (m : Nat) :
    (∃ t, Solves (available n k m) t ∧ t.depth = bits (classes n k m) + s.toNat ∧ (s → Both t)) ∧
    ∀ t, Solves (available n k m) t → (s → Both t) → bits (classes n k m) + s.toNat ≤ t.depth := by
  apply (windows n k m pos).cost
  have a := Nat.pow_pos (by decide : 0 < 2) (n := m)
  have b := Nat.pow_le_pow_right (Nat.succ_pos (2^m)) nonempty
  rw [Nat.pow_one] at b
  change 2^m+1 ≤ (2^m+1)^k at b
  have c := Nat.pow_pos (by omega : 0 < (2^m+1)^k-1) (n := n)
  exact Nat.succ_lt_succ c

theorem size : bits (classes 512 8 2) = 9511 := by
  decide +kernel

theorem replay :
    (∃ t, Solves (available 512 8 2) t ∧ t.depth = 9512 ∧ Both t) ∧
    ∀ t, Solves (available 512 8 2) t → Both t → 9512 ≤ t.depth := by
  simpa only [size,Bool.toNat_true,true_implies] using
    priced true (by decide : 0 < 512) (by decide : 0 < 8) 2

end Pinwheel.Collective.Formula
