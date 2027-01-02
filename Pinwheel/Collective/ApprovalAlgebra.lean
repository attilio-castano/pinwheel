import Pinwheel.Collective.ApprovalSection

/-! Two invertible pairings differing in one entry. Their
difference has rank two as a bilinear pairing on four-bit words.
The relative difference is square-zero. -/
namespace Pinwheel.Collective.Triangle.Approval

variable {p q : Side} {d : Nat → Bool} {m n u x y : Mask} {a a' b c : M} {i : Slot}

def Thin (x : M) : Prop := x ≠ 0 ∧ x ∉ gl
instance (x : M) : Decidable (Thin x) := by unfold Thin; infer_instance

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

theorem changed : ∀ x y : M, Thin x → ∃ z : M, pair y z = false ∧ mul z x ≠ 0 := by
  decide +kernel

theorem stronger : ∀ x y : M, x ≠ 0 → (∀ c : M, pair x c → pair y c) → x = y := by
  decide +kernel

theorem vanish : ∀ x y z : M, x ∈ gl → Thin y → x ^^^ y ∈ gl →
    mul y (mul (adj x) (mul y z)) = 0 := by
  decide +kernel

theorem reverse : ∀ a x, a ∈ gl → mul (mul x (adj a)) a = x := by
  decide +kernel

theorem share (ha : a ∈ gl) (ha' : a' ∈ gl) (small : Thin (a ^^^ a'))
    (eq : mul a' b = mul (a ^^^ a') c) : mul (a ^^^ a') b = 0 := by
  have both : (a' ^^^ (a ^^^ a')) ∈ gl := by
    rw [BitVec.xor_comm a a', ← BitVec.xor_assoc]
    simpa using ha
  have folded := vanish a' (a ^^^ a') c ha' small both
  rwa [← eq, cancelLeft _ _ ha'] at folded

end Pinwheel.Collective.Triangle.Approval
