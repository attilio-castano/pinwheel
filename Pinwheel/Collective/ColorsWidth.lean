import Pinwheel.Collective.ColorsBlocks

/-! The length of an all-pass run followed by a miss is determined
by its price, up to two extra positions. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}

theorem joinOn (m n : Nat) : on (m+n) = on m ++ on n := by
  simp [on,List.replicate_append_replicate]

theorem multiples (hk : 3 ≤ k) (d : Nat) : Returns k (on ((k+1)*d)) := by
  induction d
  · exact ⟨fun _ h => h,fun _ _ _ _ h => h⟩
  rename_i d ih
  rw [Nat.mul_succ,joinOn]
  exact ih.seq (lap_returns hk)

theorem residue (hk : 3 ≤ k) (ok : Returns k (on m ++ false::u)) :
    m % (k+1) = 0 ∨ m % (k+1) = 2 := by
  have sep : on m = on ((k+1)*(m/(k+1))) ++ on (m%(k+1)) := by
    rw [← joinOn,Nat.div_add_mod]
  rw [sep,List.append_assoc] at ok
  have rest := (multiples hk _).tail ok
  by_cases z : m%(k+1) = 0
  · exact Or.inl z
  exact Or.inr (interrupted hk (by omega) (by have := Nat.mod_lt m (by omega : 0 < k+1); omega) rest)

theorem allLaps (k m : Nat) : laps k 0 (on m) = m/(k+1) := by
  simpa [laps] using before k 0 m []

theorem blockWidth (hk : 3 ≤ k) (b : Block k w) :
    w.length = (k+1)*turns k w full ∨ w.length = (k+1)*turns k w full + 2 := by
  have ok := b.1 full
  rw [b.2.1] at ok
  have rem := residue hk ok
  rw [turns,b.2.1,allLaps]
  have := Nat.div_add_mod w.length (k+1)
  omega

theorem blockLimit (hk : 3 ≤ k) (b : Block k w) :
    w.length+1 ≤ (k+4)*turns k w full := by
  have := blockWidth hk b
  have pos := b.2.2
  rw [show k+4 = k+1+3 by omega,Nat.add_mul]
  omega

end Pinwheel.Collective.Colors
