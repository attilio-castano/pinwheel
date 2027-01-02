import Pinwheel.Collective.TallyEdges

/-! Above n(n−1) there is no room to divide out even a factor of two.
A primitive relation is necessary for a successful four-point table. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {x y u v w : Four} {a b c d e f i j k l m n p q r s g : Int}

def scaled (p : Int) (v : Four) : Four := ⟨p*v.h,p*v.b,p*v.a,p*v.z⟩

def Common (p : Int) (v : Four) := p ∣ v.h ∧ p ∣ v.b ∧ p ∣ v.a ∧ p ∣ v.z

structure Full (n : Int) (x y : Four) : Prop where
  region : Region n x y
  primitive : ∀ p, 2 ≤ p → Common p (minor x y) → False

theorem mulMax (pos : 0 ≤ p) (a : Int) :
    max (p*a) 0 = p * max a 0 := by
  by_cases h : 0 ≤ a
  · rw [Int.max_eq_left h,Int.max_eq_left (Int.mul_nonneg pos h)]
  have le := Int.mul_nonpos_of_nonneg_of_nonpos pos (show a ≤ 0 by omega)
  rw [Int.max_eq_right (by omega : a ≤ 0),Int.max_eq_right le,Int.mul_zero]

theorem scaledMass (pos : 0 ≤ p) (v : Four) : mass (scaled p v) = p * mass v := by
  simp only [mass,total,positive,scaled,Int.mul_add,mulMax pos]

theorem scaledKernel (pos : 0 < p) (rel : Kernel x y (scaled p v)) : Kernel x y v := by
  have h (x : Four) : dot x (scaled p v) = p*dot x v := by
    dsimp [dot,scaled]
    grind
  have t : total (scaled p v) = p*total v := by simp [total,scaled,Int.mul_add]
  simpa [Kernel,h,t,Int.mul_eq_zero,Int.ne_of_gt pos] using rel

theorem Common.out (ok : Common p v) : ∃ w, v = scaled p w := by
  obtain ⟨⟨h,a⟩,⟨b,c⟩,⟨e,f⟩,⟨z,l⟩⟩ := ok
  exact ⟨⟨h,b,e,z⟩,Four.ext a c f l⟩

theorem primitive (size : 2 ≤ n) (big : n*(n-1) ≤ g) (r : Region n x y)
    (ok : Unique x y g) : Full n x y := by
  refine ⟨r,?_⟩
  intro p pos all
  obtain ⟨w,e⟩ := all.out
  have rel := relation x y
  have high := r.ceiling
  rw [e] at rel
  rw [e,scaledMass (by omega)] at high
  have lo : 2*n ≤ n*n := Int.mul_le_mul_of_nonneg_right size (by omega)
  have limit : mass w ≤ g := by
    apply Classical.byContradiction
    intro no
    rw [Int.mul_sub,Int.mul_one] at big
    have := Int.mul_le_mul_of_nonneg_right pos (show 0 ≤ mass w by omega)
    omega
  have zeroW := ok.sharp w (scaledKernel (by omega) rel) limit
  apply r.nonzero (by omega) (by rw [Int.mul_sub,Int.mul_one] at big; omega) ok
  rw [e,zeroW]
  simp [scaled,show (0 : Four) = ⟨0,0,0,0⟩ from rfl]

theorem areaDiv (u : p ∣ a) (v : p ∣ b) (w : p ∣ c) (d e f : Int) :
    p ∣ area a b c d e f := by
  exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left u) (Int.dvd_mul_of_dvd_left v))
    (Int.dvd_mul_of_dvd_left w)

theorem Full.axis (r : Full n x y) (pos : 2 ≤ p) (all : Common p x) : False := by
  obtain ⟨h,b,a,z⟩ := all
  exact r.primitive _ pos ⟨areaDiv b a z _ _ _,areaDiv a h z _ _ _,
    areaDiv h b z _ _ _,areaDiv a b h _ _ _⟩

theorem Full.swap (r : Full n x y) : Full n y x := by
  refine ⟨by have := r.region; unfold Region Point at this ⊢; omega,?_⟩
  have eq : minor y x = -(minor x y) := by
    change minor y x = ⟨-(minor x y).h,-(minor x y).b,-(minor x y).a,-(minor x y).z⟩
    simp only [minor,Four.mk.injEq,area]
    exact ⟨by grind,by grind,by grind,by grind⟩
  intro p pos bad
  apply r.primitive p pos
  rw [eq] at bad
  change Common p ⟨-(minor x y).h,-(minor x y).b,-(minor x y).a,-(minor x y).z⟩ at bad
  simpa [Common,Int.dvd_neg] using bad

end Pinwheel.Collective.Tally
