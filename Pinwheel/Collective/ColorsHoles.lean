import Pinwheel.Collective.ColorsRhythm

/-! With two surplus positions, any miss has a partner. The two
positions are one and two steps after whole-turn boundaries. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {p h : Nat}

def Holes (u : List Bool) (p q : Nat) :=
  ∀ i, 1 ≤ i → i ≤ u.length → (pulse u i = true ↔ i ≠ p ∧ i ≠ q)

theorem boundaries (p q r : Nat) :
    Holes (on p ++ false::(on q ++ false::on r)) (p+1) (p+q+2) := by
  intro i lo hi
  rw [signalCut,signalCut,signalRun]
  simp only [List.length_append,List.length_cons,on,List.length_replicate] at hi
  omega

theorem Rich.holes (hk : 3 ≤ k) (good : Rich k u) (fee : laps k 0 u = d)
    (miss : u ≠ on u.length) :
    u.length = (k+1)*d+2 ∧ ∃ a b, a ≤ b ∧ b ≤ d ∧ Holes u ((k+1)*a+1) ((k+1)*b+2) := by
  obtain ⟨a,b,c,count,form⟩ := good.1.twoMisses hk miss good.2.2
  rw [fee] at count
  rw [count]
  refine ⟨?_,a,a+b,by omega,by omega,?_⟩
  · rw [form]
    simp only [List.length_append,List.length_cons,on,List.length_replicate,Nat.mul_add]
    omega
  rw [form,Nat.mul_add]
  exact boundaries _ _ _

theorem Rich.long (good : Rich k u) : k+1 ≤ u.length := by
  have pos := good.2.1
  have := Nat.mul_le_mul_left (k+1) pos
  have := lap_bound k 0 u
  omega

theorem Rich.front (hk : 3 ≤ k) (good : Rich k u) (start : pulse u 1 = true)
    (p : Nat) (pos : 1 ≤ p) (le : p ≤ k+1) : pulse u p = true := by
  have size := good.long
  by_cases full : u = on u.length
  · rw [full,signalRun]; omega
  obtain ⟨_,a,b,ab,_,holes⟩ := good.holes hk rfl full
  have := (holes 1 (by omega) (by omega)).mp start
  have := Nat.mul_le_mul_left (k+1) ab
  rw [holes p pos (by omega)]
  have posA : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (fun z => by subst a; simp_all)
  have := Nat.mul_le_mul_left (k+1) posA
  omega

theorem Rich.back (hk : 3 ≤ k) (good : Rich k u) (first : pulse u 1 = false)
    (next : pulse u 2 = true) (fee : laps k 0 u = d) :
    u.length = (k+1)*d+2 ∧ ∃ b, 1 ≤ b ∧ b ≤ d ∧ Holes u 1 ((k+1)*b+2) := by
  have size := good.long
  have miss : u ≠ on u.length := by
    intro eq
    rw [Bool.eq_false_iff,ne_eq,eq,signalRun] at first
    omega
  obtain ⟨len,a,b,_,le,holes⟩ := good.holes hk fee miss
  have gap := mt (holes 1 (by omega) (by omega)).mpr (Bool.eq_false_iff.mp first)
  have pos := (holes 2 (by omega) (by omega)).mp next
  rw [show (k+1)*a+1 = 1 by omega] at holes
  exact ⟨len,b,Nat.one_le_iff_ne_zero.mpr (fun eq => by rw [eq] at pos; simp at pos),le,holes⟩

theorem Rich.span (hk : 3 ≤ k) (good : Rich k u) (fee : laps k 0 u = 2)
    (first : pulse u 1 = true) (mid : pulse u (k+2) = true)
    (last : pulse u (2*(k+1)+2) = true) : u = on u.length := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨len,a,b,ab,le,holes⟩ := good.holes hk fee miss
  have h := (holes 1 (by omega) (by rw [len]; omega)).mp first
  have m := (holes (k+2) (by omega) (by rw [len]; omega)).mp mid
  have z := (holes (2*(k+1)+2) (by omega) (by rw [len]; omega)).mp last
  have ha : a ≠ 0 := fun eq => by rw [eq] at h; simp at h
  have hb : a ≠ 1 := fun eq => by rw [eq] at m; simp at m
  rw [show b = 2 by omega,Nat.mul_comm (k+1) 2] at z
  exact z.2 rfl

end Pinwheel.Collective.Colors
