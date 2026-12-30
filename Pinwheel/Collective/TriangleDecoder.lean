import Pinwheel.Collective.TriangleProjection

/-! There is an invertible input with only four active slots.
The two projections then fill the whole four-bit cube. The
trilinear form forces the decoder to be parity on counts 0..4. -/
namespace Pinwheel.Collective.Triangle

def HasFour (e : Side) := ∃ a ∈ gl, weight (e a) = 4

variable {e f g : Side} {d : Nat → Bool} {a b c : M} {x y m : Mask}

private theorem high (h : Code e f g d) (no : ¬HasFour e) (ok : a ∈ gl) :
    5 ≤ weight (e a) := by
  have := h.lit ok
  have ne : weight (e a) ≠ 4 := fun eq => no ⟨a, ok, eq⟩
  omega

private theorem medium (h : Code e f g d) (no : ¬HasFour e) :
    ∃ a ∈ gl, weight (e a) = 5 := by
  apply Classical.byContradiction
  intro none
  have full (x : M) (mem : x ∈ gl) : e x = 63 := by
    have := high h no mem
    have := maxWeight (e x)
    have ne : weight (e x) ≠ 5 := fun eq => none ⟨x, mem, eq⟩
    apply weightMax
    omega
  exact (by decide : (6 : M) ≠ 7) (h.injective ((full 6 (by decide)).trans (full 7 (by decide)).symm))

private theorem inLarge (p : weight m = 5) (q : 5 ≤ weight (f b)) :
    project m f b ∈ large m := by
  exact List.mem_filter.mpr ⟨inCube m f b, decide_eq_true (five _ _ p q)⟩

private theorem reaches (h : Code e f g d) (ok : a ∈ gl)
    (p : weight (e a) = 5) (no : ¬HasFour f) :
    ∃ b ∈ gl, project (e a) f b = e a := by
  have sub : gl.map (project (e a) f) ⊆ large (e a) := by
    intro x mem
    obtain ⟨b, yes, rfl⟩ := List.mem_map.mp mem
    exact inLarge p (high h.shift no yes)
  apply onto (h.left ok) distinct sub (six.trans (volumeFive _ p).symm)
  simp [large, cubeMem, p]

theorem Code.sparse (h : Code e f g d) : HasFour e ∨ HasFour f ∨ HasFour g := by
  by_cases i : HasFour e
  · exact .inl i
  by_cases j : HasFour f
  · exact .inr (.inl j)
  refine .inr (.inr ?_)
  apply Classical.byContradiction
  intro k
  obtain ⟨a, ok, p⟩ := medium h i
  obtain ⟨b, valid, full⟩ := reaches h ok p j
  obtain ⟨x, hx, y, hy, ne, one, two⟩ := twice a b ok valid (d 4)
  have largeAt (z : M) (mem : z ∈ gl) (other : tri a b z ≠ d 4) : project (e a) g z = e a := by
    have pc := inLarge (f := g) p (high h.shift.shift k mem)
    apply (noMiddle _ p _ pc).resolve_left
    intro small
    apply other
    rw [← h.projected, full, cubeMem.mp (inCube (e a) g z), small]
  exact ne (h.right ok ((largeAt x hx one).trans (largeAt y hy two).symm))

theorem more (mem : x ∈ cube m) (lt : weight x < weight m) :
    ∃ i, bit m i ∧ ¬bit x i := by
  have low (i : Slot) : bit x i → bit m i := by
    have one := congrArg (fun z : Mask => bit z i) (cubeMem.mp mem)
    exact Bool.and_eq_right_iff_imp.mp (by simpa [bit] using one)
  apply Classical.byContradiction
  intro no
  suffices x = m by rw [this] at lt; omega
  apply BitVec.eq_of_getElem_eq
  intro j hj
  exact Bool.eq_iff_iff.mpr ⟨low ⟨j,hj⟩, fun h => Classical.byContradiction fun ne =>
    no ⟨⟨j,hj⟩, h, ne⟩⟩

theorem zeroCube (m : Mask) : 0 ∈ cube m := by
  exact cubeMem.mpr BitVec.and_zero

theorem oneCube (i : Slot) (ok : bit m i) : single i ∈ cube m := by
  rw [cubeMem, unitProj, if_pos ok]

private theorem small (h : Code e f g d) (ok : a ∈ gl) (four : weight (e a) = 4) :
    d 0 = false ∧ d 1 = true := by
  obtain ⟨b, zero⟩ := full (h.left ok) four (zeroCube _)
  have no : d 0 = false := by
    have yes := h.projected a b 0
    rw [zero, show ∀ y : Mask, 0 &&& y = 0 by decide +kernel, show weight 0 = 0 by decide,
      tri, pairZero] at yes
    exact yes
  refine ⟨no, ?_⟩
  obtain ⟨i, lit, _⟩ := more (zeroCube (e a)) (by rw [four]; decide)
  obtain ⟨x, one⟩ := full (h.left ok) four (oneCube i lit)
  apply Classical.byContradiction
  intro off
  have eq : mul a x = mul a b := by
    apply nondegenerate
    intro z
    change tri a x z = tri a b z
    rw [← h.projected, ← h.projected, one, zero, BitVec.and_comm (single i), unitProj]
    split <;> simp [singleWeight, Bool.eq_false_iff.mpr off, show weight 0#6 = 0 by decide, no]
  have same : x = b := by rw [← cancelLeft a x ok, eq, cancelLeft a b ok]
  rw [same, zero] at one
  have impossible := congrArg weight one
  rw [singleWeight, show weight 0 = 0 by decide] at impossible
  omega

theorem linearMiddle (a b c z : M) :
    tri a (b ^^^ c) z = (tri a b z ^^ tri a c z) := by
  rw [← rotate z, ← rotate z a b, ← rotate z a c]
  exact linear _ _ _

theorem projectedLinear (h : Code e f g d) (ok : a ∈ gl) (four : weight (e a) = 4)
    (x y : M) : project (e a) f (x ^^^ y) =
      project (e a) f x ^^^ project (e a) f y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  let j : Slot := ⟨i, hi⟩
  rw [BitVec.getElem_xor]
  by_cases hit : bit (e a) j
  · obtain ⟨z, pick⟩ := full (h.right ok) four (oneCube j hit)
    obtain ⟨no, yes⟩ := small h ok four
    have readBit (b : M) : tri a b z = bit (project (e a) f b) j := by
      rw [← h.projected, pick, unitProj]
      cases bit (project (e a) f b) j <;> simp [no, yes, singleWeight, show weight 0#6 = 0 by decide]
    simpa only [readBit, bit, j] using linearMiddle a x y z
  have off : (e a)[i] = false := Bool.eq_false_iff.mpr hit
  simp [project, off]

private theorem additive (h : Code e f g d) (ok : a ∈ gl) (four : weight (e a) = 4)
    (p : x ∈ cube (e a)) (q : y ∈ cube (e a)) :
    x ^^^ y ∈ cube (e a) ∧
      d (weight (x ^^^ y)) = (d (weight x) ^^ d (weight y)) := by
  obtain ⟨b, rfl⟩ := full (h.left ok) four p
  obtain ⟨c, rfl⟩ := full (h.left ok) four q
  obtain ⟨z, cz⟩ := full (h.right ok) four (cubeMem.mpr BitVec.and_self)
  have value (t : M) : d (weight (project (e a) f t)) = tri a t z := by
    rw [← h.projected, cz, BitVec.and_comm _ (e a), cubeMem.mp (inCube _ _ _)]
  rw [← projectedLinear h ok four]
  exact ⟨inCube _ _ _, by rw [value, value, value, linearMiddle]⟩

theorem odd_next (n : Nat) : odd (n+1) = !odd n := by
  rw [Bool.eq_iff_iff]
  simp [odd]
  omega

theorem Code.forced (h : Code e f g d) (smallMask : HasFour e) (j : Nat) (le : j ≤ 4) :
    d j = odd j := by
  obtain ⟨a, ok, four⟩ := smallMask
  obtain ⟨no, yes⟩ := small h ok four
  suffices (∃ x ∈ cube (e a), weight x = j) ∧ d j = odd j from this.2
  induction j
  · exact ⟨⟨0, zeroCube _, rfl⟩, no⟩
  rename_i j ih
  obtain ⟨⟨x, mem, size⟩, same⟩ := ih (by omega)
  obtain ⟨i, lit, off⟩ := more mem (by omega)
  obtain ⟨joined, extend⟩ := additive h ok four mem (oneCube i lit)
  rw [plusOne _ _ off, singleWeight, size, yes, same, Bool.xor_true, ← odd_next] at extend
  exact ⟨⟨_, joined, by rw [plusOne _ _ off, size]⟩, extend⟩

theorem Code.low (h : Code e f g d) (j : Nat) (le : j ≤ 4) : d j = odd j := by
  rcases h.sparse with i | j' | k
  · exact h.forced i j le
  · exact h.shift.forced j' j le
  exact h.shift.shift.forced k j le

end Pinwheel.Collective.Triangle
