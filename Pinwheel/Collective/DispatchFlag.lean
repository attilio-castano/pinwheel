import Pinwheel.Collective.DispatchDistinct

/-! A fixed staffing probe halves the word space. Either zero or the forbidden
all-ones word lies in the same half as the bids, forcing strict slack. -/
namespace Pinwheel.Collective.Dispatch

variable {n s a b d z j m k t : Nat} {i v : Fin n} {x y : Fin (2^s)}
  {r u : Price s} {F : Format n s}

def skipBit (d j x : Nat) : Admit.Message d := fun i =>
  x.testBit (if i.val < j then i.val else i.val+1)

def unusedKey (d : Nat) (b : Bool) := if b then 2^(d+1)-1 else 0

theorem skipBit_exact (hj : j ≤ d) (a : m < 2^(d+1)) (h : k < 2^(d+1))
    (same : m.testBit j = k.testBit j) (e : skipBit d j m = skipBit d j k) : m = k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases p : d < i
  · have w := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ i from p)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a w),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h w)]
  rcases Nat.lt_trichotomy i j with u|u|u
  · have y : i < d := by omega
    simpa [skipBit,u] using congrFun e ⟨i,y⟩
  · rw [u,same]
  simpa [skipBit,show ¬ i-1 < j by omega,Nat.sub_add_cancel (show 1 ≤ i by omega)] using
    congrFun e ⟨i-1,by omega⟩

variable {tag : Bool} {w : Fin k → Nat}

def extra (d : Nat) (tag : Bool) (w : Fin k → Nat) : Fin (k+1) → Nat :=
  Fin.cases (unusedKey d tag) w

theorem add_key (a : Function.Injective w) (h : ∀ i, 0 < w i ∧ w i+1 < 2^(d+1)) :
    Function.Injective (extra d tag w) := by
  intro i v e
  cases i using Fin.cases <;> cases v using Fin.cases <;>
    simp only [extra,Fin.cases_zero,Fin.cases_succ] at e
  · rfl
  · rename_i t
    have := h t
    cases tag <;> simp [unusedKey] at e <;> omega
  · rename_i t
    have := h t
    cases tag <;> simp [unusedKey] at e <;> omega
  exact congrArg Fin.succ (a e)

theorem extra_shared (hj : j ≤ d) (h : ∀ i, 0 < w i ∧ w i+1 < 2^(d+1))
    (e : ∀ i, (w i).testBit j = tag) (t : Fin (k+1)) :
    extra d tag w t < 2^(d+1) ∧ (extra d tag w t).testBit j = tag := by
  cases t using Fin.cases
  · have p := Nat.two_pow_pos (d+1)
    cases tag <;> simp [extra,unusedKey,Nat.testBit_two_pow_sub_one,p] <;> omega
  rename_i t
  simp only [extra,Fin.cases_succ,e,and_true]
  exact Nat.lt_of_succ_lt (h t).2

theorem half (hj : j ≤ d) (a : Function.Injective w)
    (h : ∀ i, 0 < w i ∧ w i+1 < 2^(d+1)) (e : ∀ i, (w i).testBit j = tag) : k < 2^d := by
  have u := extra_shared hj h e
  apply Rounds.bitCost (p:=1) (fun i => Admit.binary (skipBit d j (extra d tag w i)))
  intro i v b
  apply add_key a h (tag:=tag)
  exact skipBit_exact hj (u i).1 (u v).1 ((u i).2.trans (u v).2.symm) (Admit.binary_inj b)

theorem ExactBids.cost (z : ExactBids F) (width : F.width = d+1) (hj : j ≤ d)
    (e : ∀ i x, (F.bid i x).testBit j = tag) : n*2^s < 2^d := by
  apply half hj z.names _ (tag:=tag) (fun _ => e _ _)
  intro t
  unfold encodeBid
  rw [←width]
  refine ⟨?_,z.fit _ _⟩
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (z.accepts _ _ 0 (Nat.zero_le _))

theorem oddTag (i : Fin n) (x : Fin (2^s)) : ((marked n s a).bid i x).testBit 0 = true := by
  simp [marked,Nat.testBit_zero]

theorem bookTag (p : Offer s) : ((marked n s a).fallback p).testBit 0 = p.isNone := by
  cases p <;> simp [marked,Nat.testBit_zero]

theorem optimal (z : ExactBids F) (width : F.width = d+1) (hj : j ≤ d)
    (e : ∀ i x, (F.bid i x).testBit j = tag) (lo : 2^a ≤ n) :
    (marked n s (a+1)).width ≤ F.width := by
  have p := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2^s) lo) (z.cost width hj e)
  rw [←Nat.pow_add] at p
  have v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp p
  simp only [marked]
  omega

theorem dense_optimal (z : ExactBids F) (lo : 2^a ≤ n+1) (v : Fin n) :
    (dense n s (a+1)).width ≤ F.width := by
  have p := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^s) lo) (Nat.lt_of_succ_lt (z.minimum v))
  rw [←Nat.pow_add] at p
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp p

end Pinwheel.Collective.Dispatch
