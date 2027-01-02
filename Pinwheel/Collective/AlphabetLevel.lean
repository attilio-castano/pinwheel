import Pinwheel.Collective.AlphabetBlocks

/-! Different priority blocks first disagree strictly before either payload begins. -/
namespace Pinwheel.Collective.Alphabet

variable {i j l m u w x y p q v : Nat} {r : Nat → Nat}
  {t : Mask} {xs : List Mask}
  {k : Nat}

structure Split (x y k : Nat) : Prop where
  higher : ∀ p, k < p → x / 2^p = y / 2^p
  lower : ∀ p, p ≤ k → x / 2^p < y / 2^p

theorem level (lt : x < y) (lim : y < 2^w) : ∃ k, k < w ∧ Split x y k := by
  have close : x / 2^w = y / 2^w := by
    rw [Nat.div_eq_of_lt lim,Nat.div_eq_of_lt (Nat.lt_trans lt lim)]
  obtain ⟨m,e,h⟩ := first (P:=fun i => x/2^i = y/2^i) close
  cases m
  · simp at e; omega
  rename_i k
  refine ⟨k,h w close,?_,?_⟩
  · intro p b
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le b
    rw [Nat.pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,e]
  · intro p b
    exact Nat.lt_of_le_of_ne (Nat.div_le_div_right (Nat.le_of_lt lt))
      (fun eq => Nat.not_le_of_lt (Nat.lt_succ_of_le b) (h p eq))

theorem Split.bits (s : Split x y k) : x.testBit k = false ∧ y.testBit k = true := by
  have e := s.higher (k+1) (Nat.le_refl _)
  have l := s.lower k (Nat.le_refl _)
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at e
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not,decide_eq_true_eq]
  omega

theorem Split.common (s : Split x y k) (hi : k < p) : x.testBit p = y.testBit p := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,s.higher _ hi]

theorem Split.both (s : Split x y k) (e : x + 2^p ≤ y) (a : 2^q ∣ y) :
    p ≤ k ∧ q ≤ k := by
  constructor
  · by_cases h : k < p
    · have z := Nat.div_le_div_right (c:=2^p) e
      rw [Nat.add_div_right _ (Nat.two_pow_pos _),s.higher p h] at z
      omega
    · omega
  · by_cases h : k < q
    · have lt := Nat.lt_of_div_lt_div (s.lower k (Nat.le_refl _))
      obtain ⟨b,rfl⟩ := a
      have z := s.higher q h
      rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at z
      have u := (Nat.le_div_iff_mul_le (Nat.two_pow_pos q)).mp (Nat.le_of_eq z.symm)
      rw [Nat.mul_comm b] at u
      omega
    · omega

end Pinwheel.Collective.Alphabet
