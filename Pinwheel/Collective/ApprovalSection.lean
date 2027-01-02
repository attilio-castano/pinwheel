import Pinwheel.Collective.TriangleMinimum

/-! Allow an arbitrary duration decoder but fix the active mask
of the two private streams. The requested bilinear form is invertible. -/
namespace Pinwheel.Collective.Triangle.Approval

variable {p q : Side} {d : Nat → Bool} {m n u x y : Mask} {a a' b c : M} {i : Slot}

structure Section (a : M) (m : Mask) (p q : Side) (d : Nat → Bool) : Prop where
  unit : a ∈ gl
  reads : ∀ b c, d (weight (m &&& p b &&& q c)) = tri a b c

theorem Section.first (h : Section a m p q d) : Injects (project m p) := by
  intro b c eq
  have same : mul a b = mul a c := by
    apply nondegenerate
    intro z
    change tri a b z = tri a c z
    rw [← h.reads, ← h.reads, show m &&& p b = m &&& p c from eq]
  rw [← cancelLeft a b h.unit, same, cancelLeft a c h.unit]

theorem Section.second (h : Section a m p q d) : Injects (project m q) := by
  intro c e eq
  have same : mul c a = mul e a := by
    apply nondegenerate
    intro b
    change tri c a b = tri e a b
    rw [rotate, rotate e, ← h.reads, ← h.reads, BitVec.and_assoc, BitVec.and_assoc,
      BitVec.and_comm (p b), BitVec.and_comm (p b), ← BitVec.and_assoc, ← BitVec.and_assoc, show m &&& q c = m &&& q e from eq]
  rw [← cancelRight a c h.unit, same, cancelRight a e h.unit]

theorem Section.atLeast (h : Section a m p q d) : 4 ≤ weight m := by
  exact enough h.first

theorem leftZero : ∀ z, mul 0 z = 0 := by
  decide +kernel

theorem Section.noRow (h : Section a m p q d) (empty : ∀ c, tri a b c = false) : b = 0 := by
  have zero : mul a b = 0 := nondegenerate fun c => (empty c).trans (zeroPair c).symm
  rw [← cancelLeft a b h.unit, zero, mulZero]

theorem Section.noColumn (h : Section a m p q d) (empty : ∀ b, tri a b c = false) : c = 0 := by
  have zero : mul c a = 0 := by
    apply nondegenerate
    intro b
    rw [zeroPair]
    exact (rotate c a b).trans (empty b)
  rw [← cancelRight a c h.unit, zero, leftZero]

theorem Section.early (h : Section a m p q d) (four : weight m = 4) :
    d 0 = false ∧ d 1 = true ∧ project m p 0 = 0 := by
  obtain ⟨b, hit⟩ := full h.first four (zeroCube _)
  have readZero (c : M) : d 0 = tri a b c := by
    simpa only [show m &&& p b = 0 from hit,
      show ∀ v : Mask, 0 &&& v = 0 by decide +kernel, show weight 0 = 0 from rfl]
      using h.reads b c
  have no : d 0 = false := (readZero 0).trans (pairZero _)
  have eq := h.noRow (b := b) fun c => (readZero c).symm.trans no
  subst b
  refine ⟨no, ?_, hit⟩
  obtain ⟨j, lit, _⟩ := more (zeroCube m) (by rw [four]; decide)
  obtain ⟨x, one⟩ := full h.first four (oneCube j lit)
  apply Classical.byContradiction
  intro off
  have zero : x = 0 := by
    apply h.noRow
    intro c
    rw [← h.reads, show m &&& p x = single j from one, BitVec.and_comm, unitProj]
    split <;> simp [singleWeight, Bool.eq_false_iff.mpr off, show weight 0#6 = 0 from rfl, no]
  rw [zero, hit] at one
  have bad := congrArg weight one
  rw [singleWeight, show weight 0 = 0 from rfl] at bad
  contradiction

theorem Section.readOne (h : Section a m p q d) (four : weight m = 4)
    (one : project m p b = single i) (c : M) : tri a b c = bit (q c) i := by
  obtain ⟨no, yes, _⟩ := h.early four
  rw [← h.reads, show m &&& p b = single i from one, BitVec.and_comm, unitProj]
  cases bit (q c) i <;> simp [no, yes, show weight 0#6 = 0 from rfl, singleWeight]

def Simple (m : Mask) (p : Side) (b : M) : Prop :=
  ∃ i, project m p b = single i

theorem Section.detect (h : Section a m p q d) (four : weight m = 4)
    (empty : ∀ b, Simple m p b → tri a b c = false) : c = 0 := by
  have no : m &&& q c = 0 := by
    apply BitVec.eq_of_getElem_eq
    intro j hj
    let k : Slot := ⟨j, hj⟩
    by_cases hit : bit m k
    · obtain ⟨b, one⟩ := full h.first four (oneCube k hit)
      have zero := (h.readOne four one c).symm.trans (empty b ⟨k,one⟩)
      simp [bit, k] at zero
      simp [zero]
    simp [bit, k] at hit
    simp [hit]
  apply h.noColumn
  intro b
  rw [← h.reads, BitVec.and_assoc, BitVec.and_comm (p b), ← BitVec.and_assoc, no,
    show ∀ v : Mask, 0 &&& v = 0 by decide +kernel]
  exact (h.early four).1

end Pinwheel.Collective.Triangle.Approval
