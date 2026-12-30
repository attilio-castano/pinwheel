import Pinwheel.Collective.ApprovalChange

/-! One extra position can supply at most one new Boolean function
of the right input. A useful extra position either replaces the
old singleton or changes its readout by that function. -/
namespace Pinwheel.Collective.Triangle.Approval

variable {p q : Side} {d : Nat → Bool} {m n u x y : Mask} {a a' b c : M} {i : Slot}

def extra (m n : Mask) (q : Side) (c : M) := weight (n &&& ~~~m &&& q c) == 1

def Changed (m : Mask) (p : Side) (a a' b : M) :=
  Simple m p b ∧ mul (a ^^^ a') b ≠ 0

theorem Changed.nz (ch : Changed m p a a' b) : b ≠ 0 := by
  intro eq
  subst b
  exact ch.2 (mulZero _)

theorem Changed.diff (ch : Changed m p a a' b) (eq : ∀ c, tri a b c = tri a' b c) : False := by
  apply ch.2
  apply nondegenerate
  intro c
  change tri (a ^^^ a') b c = _
  rw [firstLinear, eq, Bool.xor_self, zeroPair]

theorem narrow (limit : weight (m ||| n) ≤ 5) (four : weight m = 4) : weight (n &&& ~~~m) ≤ 1 := by
  rw [inclusion] at limit
  omega

theorem mainTerm (h : Section a m p q d) (four : weight m = 4)
    (one : project m p b = single i) (n : Mask) (c : M) :
    weight (m &&& p b &&& n &&& q c) = (bit n i && tri a b c).toNat := by
  rw [show m &&& p b = single i from one, BitVec.and_assoc, BitVec.and_comm, unitProj,
    h.readOne four one c, show bit (n &&& q c) i = (bit n i && bit (q c) i) by simp [bit]]
  cases bit n i <;> cases bit (q c) i <;> simp [singleWeight, show weight 0#6 = 0 from rfl]

theorem decodeBit (h : Section a m p q d) (four : weight m = 4) (b : Bool) :
    d b.toNat = b := by
  obtain ⟨no, yes, _⟩ := h.early four
  cases b <;> simp [no,yes]

theorem Changed.uses (ch : Changed m p a a' b) (h : Section a m p q d)
    (k : Section a' n p q d) (four : weight m = 4)
    (one : project m p b = single i) : n &&& ~~~m &&& p b ≠ 0 := by
  intro no
  have change (c : M) : tri a' b c = (bit n i && tri a b c) := by
    rw [← k.reads, split, mainTerm h four one, no, show ∀ x : Mask, 0 &&& x = 0 by decide +kernel,
      show weight 0 = 0 from rfl, Nat.add_zero, decodeBit h four]
  cases keep : bit n i
  · exact ch.nz (k.noRow (by simp [change, keep]))
  exact ch.diff (by simp [change, keep])

theorem readPair (h : Section a m p q d) (four : weight m = 4) (x y : Bool) :
    d (x.toNat + y.toNat) = if d 2 then (x || y) else (x ^^ y) := by
  obtain ⟨no, yes, _⟩ := h.early four
  cases x <;> cases y <;> cases high : d 2 <;> simp [no,yes,high]

theorem Changed.channel (ch : Changed m p a a' b) (h : Section a m p q d)
    (k : Section a' n p q d) (four : weight m = 4) (limit : weight (m ||| n) ≤ 5)
    (one : project m p b = single i) (c : M) :
    tri a' b c = d ((bit n i && tri a b c).toNat + (extra m n q c).toNat) := by
  have small := narrow limit four
  have same := (portion _ _ small).resolve_left (ch.uses h k four one)
  have bits : weight (n &&& ~~~m &&& q c) = (extra m n q c).toNat := by
    have bound := subWeight (n &&& ~~~m) (q c)
    unfold extra
    rcases show weight (n &&& ~~~m &&& q c) = 0 ∨ weight (n &&& ~~~m &&& q c) = 1 by omega
      with z | z <;> rw [z] <;> rfl
  rw [← k.reads, split, mainTerm h four one, same, bits]

theorem Changed.forms (ch : Changed m p a a' b) (h : Section a m p q d)
    (k : Section a' n p q d) (four : weight m = 4) (limit : weight (m ||| n) ≤ 5) :
    pair (mul a' b) = extra m n q ∨ pair (mul (a ^^^ a') b) = extra m n q := by
  obtain ⟨i, one⟩ := ch.1
  have eq := ch.channel h k four limit one
  cases keep : bit n i
  · left
    funext c
    change tri a' b c = _
    rw [eq, keep, Bool.false_and, Bool.toNat_false, Nat.zero_add, decodeBit h four]
  simp only [keep, Bool.true_and, readPair h four] at eq
  right
  cases high : d 2
  · funext c
    change tri (a ^^^ a') b c = _
    rw [firstLinear, eq, high]
    simp
  have nz : mul a b ≠ 0 := fun zero => ch.nz (by rw [← cancelLeft a b h.unit, zero, mulZero])
  have bigger : ∀ c, pair (mul a b) c → pair (mul a' b) c := by
    intro c lit
    change tri a b c at lit
    change tri a' b c
    rw [eq, high, lit]
    simp
  exact False.elim (ch.diff (fun c => congrArg (fun x => pair x c) (stronger _ _ nz bigger)))

theorem two (h : Section a m p q d) (k : Section a' n p q d)
    (thin : Thin (a ^^^ a')) (four : weight m = 4) (limit : weight (m ||| n) ≤ 5) :
    False := by
  obtain ⟨b, simple, nz, _⟩ := h.varies four thin 0
  obtain ⟨c, simple', nz', diff⟩ := h.varies four thin (mul (a ^^^ a') b)
  have left := Changed.forms ⟨simple,nz⟩ h k four limit
  have right := Changed.forms ⟨simple',nz'⟩ h k four limit
  have same {x y : M} (f : pair x = extra m n q) (g : pair y = extra m n q) : x = y :=
    nondegenerate (fun z => congrFun (f.trans g.symm) z)
  rcases left with l | l <;> rcases right with r | r
  · have eq : b = c := by rw [← cancelLeft a' b k.unit, same l r, cancelLeft a' c k.unit]
    exact diff (congrArg (mul (a ^^^ a')) eq.symm)
  · exact nz (share h.unit k.unit thin (same l r))
  · exact nz' (share h.unit k.unit thin (same r l))
  exact diff (same r l)

theorem unionSix (h : Section a m p q d) (k : Section a' n p q d)
    (thin : Thin (a ^^^ a')) : 6 ≤ weight (m ||| n) := by
  apply Nat.le_of_not_lt
  intro lt
  have small := Nat.le_of_lt_succ lt
  have l := h.atLeast
  have r := k.atLeast
  by_cases four : weight m = 4
  · exact two h k thin four small
  by_cases other : weight n = 4
  · rw [BitVec.xor_comm] at thin
    rw [BitVec.or_comm] at small
    exact two k h thin other small
  have identical := same small (by omega) (by omega)
  have eq : a = a' := by
    apply nondegenerate
    intro c
    have left := h.reads unit c
    have right := k.reads unit c
    rw [identical, tri, idRight] at left
    rw [tri, idRight] at right
    exact left.symm.trans right
  exact thin.1 (by simp [eq])

end Pinwheel.Collective.Triangle.Approval
