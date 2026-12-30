import Pinwheel.Collective.OddPath

/-! One owner per 2 by 2 relation around a directed odd cycle.
Compute the trace of the ordered matrix product over GF(2). This
is the binary cycle construction of Christandl and Zuiddam with
the cyclic seven-term formula used in TriangleProtocol. -/
namespace Pinwheel.Collective.Interaction.Odd

open Triangle

variable {m x y z : M} {r : Nat}

open Blackboard

def build : (d : Nat) → List (Position (2*d))
  | 0 => [⟨unit, fun i => Fin.elim0 i⟩]
  | d+1 => splice (build d)

def program (d : Nat) := pack (build d)

def trace (m : M) := dot unit m

theorem output : ∀ m, trace m = (m[0] ^^ m[3]) := by
  decide +kernel

theorem positions (d : Nat) : (build d).length + 1 = 2^(2*d+1) ∧ invertible (build d) = 1 := by
  induction d
  · decide +kernel
  rename_i d ih
  rw [build, (budget _).1, (budget _).2, ih.2]
  rw [show 2*(d+1)+1 = 2*d+1+2 by omega, Nat.pow_add, ← ih.1]
  omega

theorem cost (d : Nat) : (program d).length = 2^(2*d+1)-1 := by
  rw [program, pack, List.length_map, ← (positions d).1]
  omega

theorem peel (us : Input (r+1) M) : ∃ x xs, us = cons (r := r) x xs := by
  refine ⟨us 0, fun i => us i.succ, ?_⟩
  funext i
  cases i using Fin.cases <;> simp [cons]

theorem ordered (d : Nat) (x : M) (us : Input (2*d) M) :
    eval (program d) (cons x us) = trace ((List.ofFn us).foldl mul x) := by
  induction d generalizing x
  · rw [program, build, pack, List.map_cons, List.map_nil, step, empty, Bool.xor_false,
      Position.term, prefixHit]
    simp [hit, Duration.all, trace]
  rename_i d ih
  obtain ⟨y, ys, rfl⟩ := peel (r := 2*d+1) us
  obtain ⟨z, zs, rfl⟩ := peel (r := 2*d) ys
  rw [program, build, collapse]
  change eval (program d) _ = _
  rw [ih, List.ofFn_succ]
  simp [cons, List.ofFn_succ]

theorem fits (d : Nat) : Fits (program d) ↔ d ≤ 7 := by
  rw [Fits, cost]
  have pos : 2^0 < 2^(2*d+1) :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mpr (by omega)
  have le : 2^(2*d+1) ≤ 2^16 ↔ 2*d+1 ≤ 16 :=
    Nat.pow_le_pow_iff_right (a := 2) (by decide)
  omega

theorem receipt {a d : Nat} {u : Duration.Group (2*d+1) a 0 {}}
    {us : Input (2*d) M}
    (launch : Duration.Launch u 91 337 (wire (program d) (cons x us))) (i : Fin (2*d+1)) :
    ∃ t, Duration.Fell (u.node i) 91 t ∧
      odd (t - (337 + 5*(2^(2*d+1)-1))) = trace ((List.ofFn us).foldl mul x) ∧
      t ≤ 337 + 6*(2^(2*d+1)-1) := by
  obtain ⟨last, answer, _, bound⟩ := measured launch i
  rw [ordered, cost] at answer
  rw [cost] at bound
  exact ⟨_, last, answer, bound⟩

end Pinwheel.Collective.Interaction.Odd
