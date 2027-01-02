import Pinwheel.Collective.TriangleDecoder

/-! Collapse any alleged six-slot protocol to a six-term linear
decomposition. At most seven matrices have masks of weight above
four. Consequently every matrix is a sum of two light ones. -/
namespace Pinwheel.Collective.Triangle

variable {e f g : Side} {d : Nat → Bool} {a b c : M} {x y m : Mask}

theorem light (inj : Injects e) (a : M) :
    ∃ b, weight (e b) ≤ 4 ∧ weight (e (b ^^^ a)) ≤ 4 := by
  let bad := matrices.filter (fun x => decide (5 ≤ weight (e x)))
  have mem (x : M) : x ∈ bad ↔ 5 ≤ weight (e x) := by simp [bad, listed]
  have sub : bad.map e ⊆ heavy := by
    intro x hx
    obtain ⟨b, yes, rfl⟩ := List.mem_map.mp hx
    exact List.mem_filter.mpr ⟨allMasks _, decide_eq_true ((mem _).mp yes)⟩
  have fewBad := (distinctMap inj (List.filter_sublist.nodup nodup)).length_le_of_subset sub
  rw [List.length_map, few] at fewBad
  apply Classical.byContradiction
  intro none
  have cover : matrices ⊆ bad ++ bad.map (· ^^^ a) := by
    intro b _
    rw [List.mem_append, mem]
    by_cases low : weight (e b) ≤ 4
    · have ne : ¬weight (e (b ^^^ a)) ≤ 4 := fun h => none ⟨b,low,h⟩
      exact .inr (List.mem_map.mpr ⟨b ^^^ a, (mem _).mpr (by omega), by simp [BitVec.xor_assoc]⟩)
    exact .inl (by omega)
  have absurd := nodup.length_le_of_subset cover
  rw [size, List.length_append, List.length_map] at absurd
  change bad.length ≤ 7 at fewBad
  omega

theorem distribute (x y z : Mask) :
    (x ^^^ y) &&& z = (x &&& z ^^^ y &&& z) := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases z[j] <;> simp

private theorem odd_sum (s : List Slot) (x y : Mask) :
    odd (s.countP (bit (x ^^^ y))) = (odd (s.countP (bit x)) ^^ odd (s.countP (bit y))) := by
  induction s
  · rfl
  rename_i i s ih
  simp only [List.countP_cons, bit, BitVec.getElem_xor] at ih ⊢
  by_cases a : x[i.val] <;> by_cases b : y[i.val] <;> simp [a, b, odd_next, ih]

theorem expandXor (x y : Mask) : parity (x ^^^ y) = (parity x ^^ parity y) := by
  exact odd_sum slots x y

theorem firstLinear (x y b c : M) :
    tri (x ^^^ y) b c = (tri x b c ^^ tri y b c) := by
  rw [rotate (x ^^^ y), rotate x, rotate y]
  exact linear _ _ _

theorem Code.parityOn (h : Code e f g d) (small : weight (e a) ≤ 4) (b c : M) :
    parity (e a &&& f b &&& g c) = tri a b c := by
  have lo := Nat.le_trans (subWeight _ (g c)) (Nat.le_trans (subWeight _ (f b)) small)
  rw [parity, ← h.low _ lo, h]

theorem Code.parityCode (h : Code e f g d) : ∃ e', Code e' f g odd := by
  let b (a : M) := Classical.choose (light h.injective a)
  refine ⟨fun a => e (b a) ^^^ e (b a ^^^ a), ?_⟩
  intro a y z
  have low : weight (e (b a)) ≤ 4 ∧ weight (e (b a ^^^ a)) ≤ 4 :=
    Classical.choose_spec (light h.injective a)
  change parity _ = _
  rw [distribute, distribute, expandXor, h.parityOn low.1, h.parityOn low.2, ← firstLinear]
  simp [← BitVec.xor_assoc]

def scale (x : Mask) (p : Bool) := if p then x else 0#6

def lift (e : Side) (a : M) :=
  scale (e 1) a[0] ^^^ scale (e 4) a[2] ^^^ scale (e 2) a[1] ^^^ scale (e 8) a[3]

def coeff (e : Side) (i : Slot) := dual (fun a => bit (e a) i)

private theorem packBits : ∀ a b c d : Bool, ∀ x : M,
    pair (pack a b c d) x =
      ((a && x[0]) ^^ (b && x[2]) ^^ (c && x[1]) ^^ (d && x[3])) := by
  decide +kernel

private theorem bitScale (x : Mask) (p : Bool) (i : Slot) :
    bit (scale x p) i = (bit x i && p) := by
  cases p <;> simp [bit, scale]

theorem entries (e : Side) (a : M) (i : Slot) :
    bit (lift e a) i = pair (coeff e i) a := by
  have bitXor (x y : Mask) : bit (x ^^^ y) i = (bit x i ^^ bit y i) := BitVec.getElem_xor i.isLt
  simp only [lift, bitXor, bitScale, coeff, dual, packBits]

private theorem scaleTerm (x y z : Mask) (p : Bool) :
    parity (scale x p &&& y &&& z) = (parity (x &&& y &&& z) && p) := by
  cases p <;> simp [scale, show parity 0#6 = false by decide]

theorem Code.extend (h : Code e f g odd) : Code (lift e) f g odd := by
  intro x y z
  have bits (t : M) : parity (e t &&& f y &&& g z) = pair (mul y z) t :=
    (h t y z).trans (rotate t y z)
  change parity _ = _
  rw [rotate]
  simp only [lift, distribute, expandXor, scaleTerm, bits]
  have expand := packBits (pair (mul y z) 1) (pair (mul y z) 4) (pair (mul y z) 2)
    (pair (mul y z) 8) x
  exact expand.symm.trans (congrArg (fun m => pair m x) (recover _))

theorem Code.linearCode (h : Code e f g odd) : Code (lift e) (lift f) (lift g) odd := by
  exact h.extend.shift.extend.shift.extend.shift

end Pinwheel.Collective.Triangle
