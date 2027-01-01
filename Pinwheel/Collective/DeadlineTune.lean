import Pinwheel.Collective.DeadlineMeter

/-! Exact earliest common reserve when every rank is allowed a programmable pulse. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}

open Cadence Cycle

def maximumLow (d : Nat) := min 255 (4*d-4)

def minimumLow (d : Nat) := 4*d-259

theorem all_fields (pos : 0 < d) (limit : d ≤ 128)
    (short : 4 ≤ q) (long : q+minimumLow d ≤ 514+maximumLow d) :
    ∃ low high l r : Fin 256, (hear low high).stride = 4*d ∧
      l.val+r.val+4 + maximumLow d = q+low.val := by
  obtain ⟨l,r,t⟩ := pulseExists (q:=min q 514) (by omega) (by omega)
  let z := maximumLow d - (q-514)
  have range : minimumLow d ≤ z ∧ z ≤ maximumLow d := by
    unfold z minimumLow maximumLow at *
    omega
  have ok : z ≤ 255 ∧ z+259 ≥ 4*d ∧ z+4 ≤ 4*d := by
    unfold minimumLow maximumLow at range
    omega
  let low : Fin 256 := ⟨z,by omega⟩
  let high : Fin 256 := ⟨4*d-4-z,by omega⟩
  refine ⟨low,high,l,r,?_,?_⟩
  · simp only [hear,Profile.stride,low,high]
    omega
  · change _ = q+z
    unfold z
    omega

theorem choose_count (pos : 0 < d) (limit : d ≤ 128) (room : i < x)
    (first : 4*d*(i+1)+4 ≤ Q+maximumLow d)
    (last : Q+minimumLow d ≤ 4*d*x+514) :
    ∃ h, i < h ∧ h ≤ x ∧ ∃ low high l r : Fin 256, Tune d Q h low high l r := by
  let z := Q+maximumLow d-4
  let y := z/(4*d)
  let h := min x y
  have per : 0 < 4*d := by omega
  have fit : i < y := by
    change i+1 ≤ z/(4*d)
    rw [Nat.le_div_iff_mul_le per,Nat.mul_comm]
    unfold z
    omega
  have lower : 4*d*y+4 ≤ Q+maximumLow d := by
    have eq := Nat.div_add_mod z (4*d)
    unfold y z at *
    omega
  have upper : Q+minimumLow d ≤ 4*d*y+514 := by
    have eq := Nat.div_add_mod z (4*d)
    have rem := Nat.mod_lt z per
    have gap : 4*d+minimumLow d ≤ 511+maximumLow d := by unfold minimumLow maximumLow; omega
    unfold y z at *
    omega
  have bounds : 4*d*h+4 ≤ Q+maximumLow d ∧ Q+minimumLow d ≤ 4*d*h+514 := by
    constructor
    · have := Nat.mul_le_mul_left (4*d) (show h ≤ y by unfold h; omega)
      omega
    · rcases Nat.le_total x y with a|a
      · rw [show h=x by exact Nat.min_eq_left a]
        exact last
      · rw [show h=y by exact Nat.min_eq_right a]
        exact upper
  let q := Q+maximumLow d-4*d*h
  obtain ⟨low,high,l,r,rate,phase⟩ := all_fields (q:=q) pos limit (by unfold q; omega) (by unfold q; omega)
  refine ⟨h,by unfold h; omega,by unfold h; omega,low,high,l,r,rate,?_⟩
  unfold q at phase
  omega

end Pinwheel.Collective.Deadline
