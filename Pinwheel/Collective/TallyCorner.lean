import Pinwheel.Collective.TallyTurns

/-! Two full edges coming from different corners pay at least d in lost area. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {x y u v w : Four} {a b c d e f i j k l m n p q r s g : Int}

theorem Cop.nonzero (u : Cop n a) (size : 2 ≤ n) : a ≠ 0 := by
  rintro rfl
  exact u n size (Int.dvd_refl _) (Int.dvd_zero _)

theorem Least.product (h : Least n d) (l : InBox n a) (r : InBox n b)
    (u : Cop n a) (v : Cop n b) (both : a = 1 → b = 1 → False) :
    small (n*n-d) (n*n-a*b) := by
  have := h.size
  have := h.hi
  have := u.nonzero (by omega)
  have := v.nonzero (by omega)
  have top := Int.mul_le_mul l.2 r.2 r.1 (by omega)
  unfold small InBox at *
  have ma := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) l.1
  have mb := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) r.1
  rw [Int.mul_one] at ma
  rw [Int.one_mul] at mb
  by_cases ha : 2 ≤ a
  · have := h.first a ha u
    omega
  have hb : 2 ≤ b := by
    apply Classical.byContradiction
    intro no
    exact both (by omega) (by omega)
  have := h.first b hb v
  omega

theorem Full.corners (r : Full n x y) (h : Least n d)
    (l : x.h = n ∧ x.b = 0) (u : y.a = n ∧ y.z = 0) :
    small (n*n-d) (det x y) := by
  have region := r.region
  unfold Region Point at region
  have yh : y.h = 0 := by omega
  have xa : x.a = 0 := by omega
  have eq : det x y = n*n-x.z*y.b := by
    rw [det,l.1,l.2,u.1,u.2,yh,xa]
    grind
  rw [eq]
  apply h.product (by unfold InBox; omega) (by unfold InBox; omega)
  · intro p hi a b
    exact r.axis hi ⟨l.1.symm ▸ a,l.2.symm ▸ Int.dvd_zero _,xa.symm ▸ Int.dvd_zero _,b⟩
  · intro p hi a b
    exact r.swap.axis hi ⟨yh.symm ▸ Int.dvd_zero _,b,u.1.symm ▸ a,u.2.symm ▸ Int.dvd_zero _⟩
  intro z b
  have := h.size
  apply r.third.swap.axis (p := n-1) (by omega)
  simp [Common,Tally.third,l,u,yh,xa,z,b]

def Jump (n a b : Int) := (a = n ∧ b = 0) ∨ (b = n ∧ a = 0)

theorem Jump.dvd (h : Jump n a b) : n ∣ a ∧ n ∣ b := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem Full.second (r : Full n x y) (h : Least n d)
    (l : x.h = n ∧ x.b = 0) (u : Jump n y.a y.z) : small (n*n-d) (det x y) := by
  rcases u with a|b
  · exact r.corners h l a
  rw [← smallNeg,← detBack]
  exact r.back.corners h l b

theorem Full.axes (r : Full n x y) (h : Least n d)
    (l : Jump n x.h x.b) (u : Jump n y.a y.z) : small (n*n-d) (det x y) := by
  rcases l with a|b
  · exact r.second h a u
  rw [← smallNeg,← detFront]
  exact r.front.second h b u

theorem span (u : Point n a b) (v : Point n c d) :
    Far (n-1) (a-c) (b-d) ∨ Jump n a c ∨ Jump n b d ∨ Jump n (n-a-b) (n-c-d) := by
  unfold Far small Jump
  unfold Point at *
  omega

end Pinwheel.Collective.Tally
