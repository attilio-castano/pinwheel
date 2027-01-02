import Pinwheel.Collective.Feedback

/-! Give each slot-boundary state a small index. The two packed
jump tables are redundant data. Their contents and closure on all
36 indices are checked against four applications of the paired
phase recurrence. No reachability assumption is needed. -/
namespace Pinwheel.Collective.Feedback.Index

def entry (i : Nat) : Joint :=
  let states : Array Joint := #[
    phase 0,
    phase 1,
    phase 2,
    phase 3,
    phase 4,
    ⟨3, 6, false, false, true, false⟩,
    ⟨3, 9, false, false, true, false⟩,
    ⟨2, 0, true, false, true, false⟩,
    ⟨5, 2, true, false, false, false⟩,
    ⟨5, 5, true, false, false, false⟩,
    ⟨4, 7, false, false, false, false⟩,
    ⟨5, 10, false, false, false, false⟩,
    ⟨1, 1, true, false, true, true⟩,
    ⟨0, 3, true, false, true, false⟩,
    ⟨1, 6, true, false, true, false⟩,
    ⟨5, 8, false, false, false, false⟩,
    ⟨2, 0, true, true, true, false⟩,
    ⟨0, 0, false, true, false, false⟩,
    ⟨3, 2, false, false, true, false⟩,
    ⟨5, 2, false, false, false, false⟩,
    ⟨1, 4, true, false, true, false⟩,
    ⟨3, 0, false, false, true, false⟩,
    ⟨0, 9, true, false, false, false⟩,
    ⟨0, 10, true, false, false, false⟩,
    ⟨3, 0, false, true, true, true⟩,
    ⟨5, 0, false, true, false, true⟩,
    ⟨5, 8, true, false, false, false⟩,
    ⟨5, 10, true, false, false, false⟩,
    ⟨2, 5, true, false, true, false⟩,
    ⟨5, 5, false, false, false, false⟩,
    ⟨2, 6, true, false, true, false⟩,
    ⟨4, 1, false, false, false, true⟩,
    ⟨5, 1, false, false, false, true⟩,
    ⟨4, 2, false, false, false, false⟩,
    ⟨0, 9, true, false, true, false⟩,
    ⟨0, 10, true, false, true, false⟩]
  states[i]?.getD first

def jumps (b : Bool) : Nat :=
  if b then 0x5d8c08d332039401b05d6d901710b51344438d3002c9200103081
  else 0x79c8808a131f39401a79c69801654a51240f38d3002892001c6085

def hop (q : Nat) (b : Bool) := (jumps b >>> (6*q)) % 64

def path (q : Nat) : Nat → Nat → Nat
  | 0, _ => q
  | n+1, z => hop (path q n (z/2)) (z%2 == 1)

theorem transition : ∀ (i : Fin 36) b,
    hop i.val b < 36 ∧ entry (hop i.val b) = slot (entry i.val) b := by
  decide +kernel

theorem represented : ∀ i : Digit, entry i.val = phase i := by
  decide +kernel

theorem unique : ∀ i : Fin 36, ∀ q : Digit, entry i.val = phase q → i.val = q.val := by
  decide +kernel

theorem split (n z : Nat) : digits (n+1) z = digits n (z/2) ++ [z%2 == 1] := by
  rw [digits, digits, List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil, Nat.add_sub_cancel, Nat.sub_self,
    Nat.testBit_zero]
  have h : decide (z%2 = 1) = (z%2 == 1) := by rw [Bool.eq_iff_iff]; simp
  rw [h]
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  rw [show n-i = (n-1-i).succ by omega, Nat.testBit_succ]

theorem follow (q : Digit) (n z : Nat) :
    path q.val n z < 36 ∧ entry (path q.val n z) = run (phase q) (digits n z) := by
  induction n generalizing z
  · exact ⟨by change q.val < 36; omega, represented q⟩
  rename_i n ih
  obtain ⟨h, eq⟩ := ih (z/2)
  obtain ⟨k, step⟩ := transition ⟨_, h⟩ (z%2 == 1)
  rw [path, split, append, ← eq]
  exact ⟨k, step⟩

theorem shared (n x y : Nat) :
    mask (digits n x) (digits n y) = digits n (x &&& y) := by
  simp [mask, digits, List.zipWith_map, List.zipWith_self, Nat.testBit_and]

theorem fixed {z : Nat} (maskBits : z &&& 0x180f = 0x180f) :
    mask (transmit z) quiet = quiet := by
  rw [show quiet = transmit 0x180f by decide +kernel]
  rw [transmit, transmit, mask, List.zipWith_append (by simp), ← mask, shared, maskBits]
  rfl

theorem realizes {z n : Nat} {i j : Digit} (h : path i.val n z = j.val) :
    run (phase i) (digits n z) = phase j := by
  rw [← (follow i n z).2, h, represented]

end Pinwheel.Collective.Feedback.Index
