import Pinwheel.Collective.AdmitEdges
import Pinwheel.Collective.RoundsDigits

/-! Fixed messages need as many bits as there are edges, even with full request-side information. -/
namespace Pinwheel.Collective.Admit

open Inhibit

variable {i j k m n t b : Nat} {e : Graph} {r : Request}
  {g : Group Nat} {h : List Nat} {s : States Nat}

def binary (x : Message b) (i : Fin b) : Fin 2 := ⟨(x i).toNat,Bool.toNat_lt _⟩

def words (k : Nat) (x : Fin (2^k)) : Message k :=
  fun i => Compatibility.digits 1 k x i == 1

theorem binary_inj : Function.Injective (@binary b) := by
  intro x y eq
  funext i
  have h : (x i).toNat = (y i).toNat := congrArg Fin.val (congrFun eq i)
  cases a : x i <;> cases c : y i <;> simp_all

theorem test_digit (x y : Fin 2) (p : (x == 1) = (y == 1)) : x = y := by
  apply Fin.ext
  have h := Bool.eq_iff_iff.mp p
  simp [Fin.ext_iff] at h
  omega

theorem words_inj (k : Nat) : Function.Injective (words k) := by
  intro x y eq
  apply Compatibility.digits_injective 1 k
  exact funext (fun i => test_digit _ _ (congrFun eq i))

theorem Fixed.lower (z : Fixed n b) : edges n ≤ b := by
  have cap : 2^(edges n) ≤ 2^b := Rounds.bitCost (p:=1)
    (fun x => binary (z.enc (graph (words (edges n) x))))
    (fun _ _ same => words_inj _ (z.inject (binary_inj same)))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap

def Fixed.batch (send : Graph → Message b) (ask : Request → Message b)
    (read : Message b → Bool)
    (ok : ∀ e r, read (fun k => send e k || ask r k) = parity e r n) : Fixed n b :=
  ⟨send,fun r msg => read (fun k => msg k || ask r k),ok⟩

theorem panel (z : Fixed 256 b) : 32640 ≤ b := by
  have := triangular 256
  have := z.lower
  omega

theorem noBatch : ¬ Nonempty (Fixed 256 (2*8523)) := by
  rintro ⟨z⟩
  have := panel z
  omega

end Pinwheel.Collective.Admit
