import Pinwheel.Collective.RadixNumber

/-! The first differing bit determines the number of charged detector visits. -/
namespace Pinwheel.Collective.Radix

open Inhibit

variable {ι : Type} {g : Group ι} {s : States ι} {i : ι} {o : ι → Bool}
  {xs ys : List (ι → Bool)} {k n x y t : Nat}
  {a b : Bool} {u v : List Bool}

def bits (z : Nat) := if z = 0 then 0 else z.log2+1

theorem as_xor (hx : x < 2^n) : 2^n+x = 2^n ^^^ x := by
  have u := Nat.two_pow_add_eq_or_of_lt hx 1
  simp only [Nat.mul_one] at u
  rw [u]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : n = k
  · subst k; simp [Nat.testBit_lt_two_pow hx]
  · simp [h]

theorem shared (hx : x < 2^n) (hy : y < 2^n) : (2^n+x) ^^^ (2^n+y) = x ^^^ y := by
  rw [as_xor hx,as_xor hy,Nat.xor_comm (2^n) x,Nat.xor_assoc,← Nat.xor_assoc (2^n),Nat.xor_self,Nat.zero_xor]

theorem loss_size (hx : x < 2^n) (hy : y < 2^n) :
    bits (x ^^^ (2^n+y)) = n+1 := by
  have low := Nat.xor_lt_two_pow hx hy
  have eq : x ^^^ (2^n + y) = 2^n+(x ^^^ y) := by
    rw [as_xor low,as_xor hy,← Nat.xor_assoc,← Nat.xor_assoc,Nat.xor_comm x (2^n)]
  rw [eq]
  have positive : 0 < 2^n := Nat.two_pow_pos _
  have nz : 2^n + (x ^^^ y) ≠ 0 := by omega
  rw [bits,if_neg nz]
  exact congrArg (·+1) ((Nat.log2_eq_iff nz).mpr ⟨by omega,by rw [Nat.pow_succ]; omega⟩)

end Pinwheel.Collective.Radix
