import Pinwheel.Collective.FlowEntropySize

/-! The table compilers are within constant factors of the capacity
bound. Check concrete byte prices and symbolic tape obstructions. -/
namespace Pinwheel.Collective.Flow.Entropy

open Crossing Colors Screen Duplex

variable {C D : Type} {n k t r : Nat}

variable {b : Bool}

local instance codeEq : DecidableEq (SetOf n) := InPlace.equal

theorem solo_upper : Universal (n:=n) Trio.lower (29*2^n) := by
  intro f
  refine ⟨(Trio.book _).stream f,?_,fun _ => Row.solo_stream.1⟩
  simpa using (Row.solo_stream (f:=f) (x:=nobody)).2

theorem duo_upper : Universal (n:=n) (Duo.emit b) (18*2^n) := by
  intro f
  refine ⟨(Duo.book _).stream f,?_,fun _ => (Row.ballot_stream b).1⟩
  simpa using (Row.ballot_stream (f:=f) (x:=nobody) b).2

theorem solo_lower (u : Universal (n:=n) Trio.lower t) : n*2^n ≤ (n+2)*t := by
  exact bits u (trio n) solo_bits

theorem duo_lower (m : 2 ≤ n) (u : Universal (n:=n) (Duo.emit b) t) : 2^n ≤ 2*t := by
  exact scaled u (duo n) (duo_bits m) (by omega)

theorem raw_lower (m : 5 ≤ n) (u : Universal (n:=n) id t) : 2^n ≤ 4*t := by
  exact scaled u (physical n) (raw_bits m) (by omega)

theorem floor {s : Nat} {issue : C → Action (Fin n)} (u : Universal issue t)
    (a : Few (fun _ : C => True) k) (h : (k+1)^s < 2^(n*2^n)) : s+1 ≤ t := by
  apply Classical.byContradiction
  intro e
  have k' := Nat.le_trans (capacity u a) (Nat.pow_le_pow_right (by omega) (show t ≤ s by omega))
  exact Nat.not_le_of_lt h k'

theorem byte_solo (u : Universal (n:=8) Trio.lower t) : 214 ≤ t := by
  exact floor (s:=213) u (trio 8) (by decide +kernel)

theorem byte_duo (u : Universal (n:=8) (Duo.emit b) t) : 161 ≤ t := by
  exact floor (s:=160) u (duo 8) (by decide +kernel)

theorem byte_raw (u : Universal (n:=8) id t) : 67 ≤ t := by
  exact floor (s:=66) u (physical 8) (by decide +kernel)

theorem no_solo (m : 14 ≤ n) : ¬Universal (n:=n) Trio.lower 8190 := by
  intro h
  have k := solo_lower h
  have u : 16384 ≤ 2^n := Nat.pow_le_pow_right (by decide : 2>0) m
  have v := Nat.mul_le_mul_left n u
  omega

theorem no_duo (m : 14 ≤ n) : ¬Universal (n:=n) (Duo.emit b) 8190 := by
  intro h
  have k := duo_lower (by omega) h
  have u : 16384 ≤ 2^n := Nat.pow_le_pow_right (by decide : 2>0) m
  omega

theorem no_raw (m : 15 ≤ n) : ¬Universal (n:=n) id 8190 := by
  intro h
  have k := raw_lower (by omega) h
  have u : 32768 ≤ 2^n := Nat.pow_le_pow_right (by decide : 2>0) m
  omega

end Pinwheel.Collective.Flow.Entropy
