import Pinwheel.Collective.PointerClass
import Pinwheel.Collective.LayersLabels
import Pinwheel.Collective.AdmitCost

/-! Any fixed table message supports all the one-bit questions at once. -/
namespace Pinwheel.Collective.Pointer

open Rounds (fact)

variable {m n k q d b i : Nat}
  {σ : Type} {C : Handoff.Code (Fin q) σ} {zs : List σ}

structure Fixed (C : Handoff.Code (Fin q) σ) (zs : List σ) (d b : Nat) where
  encode : List (Table q) → Admit.Message b
  ask : Fin q → Nat → σ → Admit.Message b → Bool
  exactBit : ∀ fs, fs.length = d → ∀ x i, i < d → ∀ z ∈ zs,
    ask x i z (encode fs) = C (reach fs x i) z

theorem Fixed.same (code : Handoff.Distinct C (List.finRange q) zs)
    (fixed : Fixed C zs d b) {fs gs : List (Table q)} (left : fs.length = d)
    (right : gs.length = d) (eq : fixed.encode fs = fixed.encode gs)
    (x : Fin q) (i : Nat) (lt : i < d) :
    reach fs x i = reach gs x i := by
  apply code _ (List.mem_finRange _) _ (List.mem_finRange _)
  intro z mem
  rw [←fixed.exactBit fs left x i lt z mem,eq,fixed.exactBit gs right x i lt z mem]
  exact id

theorem Fixed.lower {C : Handoff.Code (Fin (q+1)) σ}
    (code : Handoff.Distinct C (List.finRange (q+1)) zs) (fixed : Fixed C zs (d+1) b) :
    fact (q+1)^d * (q+1)^(q+1) ≤ 2^b := by
  rw [←size]
  apply Rounds.bitCost (p:=1) (fun x => Admit.binary (fixed.encode (family q d x)))
  intro x y eq
  apply identify
  exact fixed.same code (length q d x) (length q d y) (Admit.binary_inj eq)

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 30000 in
theorem numeric : 2^26790 < fact 252^15 * 252^252 ∧ fact 252^15 * 252^252 < 2^26791 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 30000 in
theorem panel {C : Handoff.Code (Fin 252) σ}
    (code : Handoff.Distinct C (List.finRange 252) zs) (fixed : Fixed C zs 16 b) :
    26791 ≤ b ∧ 4*6115 + 2331 ≤ b := by
  have bound := Fixed.lower (q:=251) (d:=15) code fixed
  have lt := Nat.lt_of_lt_of_le numeric.1 bound
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
  omega

end Pinwheel.Collective.Pointer
