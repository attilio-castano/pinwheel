import Pinwheel.Collective.ApprovalAlgebra

/-! Among inputs testing a single position, the changes in a
pairing cannot all equal a single nonzero linear form. -/
namespace Pinwheel.Collective.Triangle.Approval

variable {p q : Side} {d : Nat → Bool} {m n u x y : Mask} {a a' b c : M} {i : Slot}

theorem Section.varies (h : Section a m p q d) (four : weight m = 4)
    {r : M} (thin : Thin r) (v : M) :
    ∃ b, Simple m p b ∧ mul r b ≠ 0 ∧ mul r b ≠ v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨c, silent, loud⟩ := changed r v thin
  apply loud
  let z := mul (mul c r) (adj a)
  have vanishes (b : M) (one : Simple m p b) : tri r b c = false := by
    by_cases nil : mul r b = 0
    · rw [tri, nil, zeroPair]
    have eq : mul r b = v := Classical.byContradiction fun ne => no ⟨b, one, nil, ne⟩
    rwa [tri, eq]
  have col : z = 0 := by
    apply h.detect four
    intro b one
    rw [rotate, rotate b, tri, show mul z a = mul c r from reverse a _ h.unit]
    exact (rotate c r b).trans (vanishes b one)
  rw [← reverse a (mul c r) h.unit, show mul (mul c r) (adj a) = 0 from col, leftZero]

theorem partition (x y : Mask) : weight x = weight (x &&& y) + weight (x &&& ~~~y) := by
  unfold weight
  induction slots
  · rfl
  rename_i i ks ih
  simp only [List.countP_cons, bit, BitVec.getElem_and, BitVec.getElem_not] at ih ⊢
  by_cases a : x[i.val] <;> by_cases b : y[i.val] <;> simp [a,b] <;> omega

theorem inclusion (x y : Mask) : weight (x ||| y) = weight x + weight (y &&& ~~~x) := by
  rw [partition (x ||| y) x]
  have inside : (x ||| y) &&& x = x := by
    apply BitVec.eq_of_getElem_eq
    intro i h
    simp; grind
  have extra : (x ||| y) &&& ~~~x = y &&& ~~~x := by
    apply BitVec.eq_of_getElem_eq
    intro i h
    simp; grind
  rw [inside, extra]

theorem portion (x y : Mask) (small : weight x ≤ 1) : x &&& y = 0 ∨ x &&& y = x := by
  by_cases empty : weight (x &&& y) = 0
  · exact .inl (zeroSize _ empty)
  have count := partition x y
  have no := zeroSize (x &&& ~~~y) (by omega)
  right
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have off := congrArg (fun x : Mask => x[i]) no
  simp at off ⊢
  grind

theorem same (sm : weight (m ||| n) ≤ 5) (left : 5 ≤ weight m) (right : 5 ≤ weight n) :
    m = n := by
  have a := inclusion m n
  have b := inclusion n m
  rw [BitVec.or_comm n] at b
  have f := zeroSize (n &&& ~~~m) (by omega)
  have g := zeroSize (m &&& ~~~n) (by omega)
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have c := congrArg (fun x : Mask => x[j]) f
  have e := congrArg (fun x : Mask => x[j]) g
  simp at c e
  exact Bool.eq_iff_iff.mpr ⟨e,c⟩

theorem split (n m x y : Mask) :
    weight (n &&& x &&& y) = weight (m &&& x &&& n &&& y) + weight (n &&& ~~~m &&& x &&& y) := by
  rw [partition (n &&& x &&& y) m]
  congr 2
  · apply BitVec.eq_of_getElem_eq
    intro j hj
    simp [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  · apply BitVec.eq_of_getElem_eq
    intro j hj
    simp [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

end Pinwheel.Collective.Triangle.Approval
