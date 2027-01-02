import Pinwheel.Collective.ApprovalCut

/-! A fourth participant independently filters the first edge set.
Full approval must leave every bit active. Refusing any one edge
can remove at most one position. -/
namespace Pinwheel.Collective.Triangle.Approval

variable {d : Nat → Bool} {e f p q : Encoder 7} {v : Seven} {z a a' b c : M} {i j : Pos}

def Reads (v : Seven) (z : M) (e p q : Encoder 7) (d : Nat → Bool) : Prop :=
  ∀ a b c, d (pop (v &&& (e a &&& p b &&& q c))) = tri (z &&& a) b c

theorem Reads.every (h : Reads v 15 e p q d) : v = 127 := by
  apply cover
  intro i
  apply Classical.byContradiction
  intro off
  apply noSix (e := fun a => cut i v &&& cut i (e a)) (f := fun b => cut i (p b))
    (g := fun c => cut i (q c)) (d := d)
  intro a b c
  rw [BitVec.and_assoc, BitVec.and_assoc (cut i v), ← cutAnd, ← cutAnd, cutOff off,
    ← BitVec.and_assoc (e a), h]
  rw [show ∀ x : M, 15 &&& x = x by decide +kernel]

theorem Reads.restrict (h : Reads v z e p q d) (off : ¬atBit v i) (ok : a ∈ gl)
    (keep : z &&& a = a) : Section a (cut i v &&& cut i (e a))
      (fun b => cut i (p b)) (fun c => cut i (q c)) d := by
  refine ⟨ok, ?_⟩
  intro b c
  rw [BitVec.and_assoc, BitVec.and_assoc (cut i v), ← cutAnd, ← cutAnd, cutOff off,
    ← BitVec.and_assoc (e a), h, keep]

theorem Reads.six (h : Reads v z e p q d) (off : ¬atBit v i)
    (ok : a ∈ gl) (keep : z &&& a = a) (ok' : a' ∈ gl) (keep' : z &&& a' = a')
    (thin : Thin (a ^^^ a')) : 6 ≤ pop v := by
  have wide := unionSix (h.restrict off ok keep) (h.restrict off ok' keep') thin
  rw [← BitVec.and_or_distrib_left] at wide
  have enough := Nat.le_trans wide (subWeight _ _)
  have size := puncture v i
  omega

def Approved (f e p q : Encoder 7) (d : Nat → Bool) : Prop :=
  ∀ z, Reads (f z) z e p q d

theorem Approved.hide (h : Approved f e p q d) (bad : z ≠ 15) :
    ∃ i, ¬atBit (f z) i := by
  apply Classical.byContradiction
  intro all
  have full := cover (f z) fun i => Classical.byContradiction fun no => all ⟨i,no⟩
  apply bad
  apply nondegenerate
  intro c
  have left := h z 15 unit c
  have right := h 15 15 unit c
  rw [full, show ∀ a : M, a &&& 15 = a by decide +kernel, tri, idRight] at left
  rw [(h 15).every, BitVec.and_self, tri, idRight] at right
  exact left.symm.trans right

theorem Approved.switch (h : Approved f e p q d) (off : ¬atBit (f z) i) (high : 6 ≤ pop (f z))
    (diff : tri z b c ≠ tri 15 b c) : atBit (e 15) i ∧ atBit (p b) i ∧ atBit (q c) i := by
  apply (intersectionBit _ _ _ _).mp
  apply Classical.byContradiction
  intro no
  have ct := oneOff _ _ off high (e 15 &&& p b &&& q c)
  rw [Bool.eq_false_iff.mpr no, Bool.toNat_false, Nat.add_zero] at ct
  have left := h z 15 b c
  have right := h 15 15 b c
  rw [ct, show ∀ a : M, a &&& 15 = a by decide +kernel] at left
  rw [(h 15).every, show ∀ v : Seven, 127 &&& v = v by decide +kernel, BitVec.and_self] at right
  exact diff (left.symm.trans right)

theorem Approved.impossible (h : Approved f e p q d) : False := by
  obtain ⟨i, veto⟩ := h.hide (z := 7) (by decide)
  obtain ⟨j, other⟩ := h.hide (z := 11) (by decide)
  have a := (h 7).six (a := 6) (a' := 7) veto (by decide) rfl (by decide) rfl (by decide)
  have b := (h 11).six (a := 9) (a' := 11) other (by decide) rfl (by decide) rfl (by decide)
  have first := h.switch (b := unit) (c := unit) veto a (by decide)
  have side := h.switch (b := unit) (c := 6) other b (by decide)
  have top := h.switch (b := 6) (c := unit) other b (by decide)
  let u := e 15 &&& p unit &&& q unit
  have one : atBit u i := (intersectionBit _ _ _ _).mpr first
  have two : atBit u j := (intersectionBit _ _ _ _).mpr ⟨side.1, side.2.1, top.2.2⟩
  have l := oneOff _ _ veto a u
  have r := oneOff _ _ other b u
  rw [one] at l
  rw [two] at r
  have same := congrArg d (Nat.add_right_cancel (l.trans r.symm))
  unfold u at same
  rw [h 7, h 11] at same
  exact (by decide : tri (7 &&& 15) unit unit ≠ tri (11 &&& 15) unit unit) same

end Pinwheel.Collective.Triangle.Approval
