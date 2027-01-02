import Pinwheel.Collective.ColorsDoubles

/-! Exact classification of any two-valued price, including the least
possible gap. Keep this separate from the cost of assigning individual charges. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {A B C P : Flag n} {α β γ ρ : Bool}
variable {p : Nat}

theorem splitGap (ok : threshold k ≤ d) (rem : ((k+1)*d)%3 ≠ 0) :
    ∃ p q, d = p+q ∧ 0 < (k+1)*p ∧ 0 < (k+1)*q ∧ ((k+1)*p)%3 ≠ 1 ∧ ((k+1)*q)%3 ≠ 1 := by
  have near : (k+1)%3 ≠ 0 := by
    intro z
    rw [Nat.mul_mod,z] at rem
    simp at rem
  unfold threshold at ok
  obtain ⟨p,pos,le,r⟩ : ∃ p, 0 < p ∧ p < d ∧ ((k+1)*p)%3 = 2 := by
    by_cases one : (k+1)%3 = 2
    · rw [if_neg near,if_pos one] at ok
      exact ⟨1,by omega,by omega,by rw [Nat.mul_one]; omega⟩
    rw [if_neg near,if_neg one] at ok
    exact ⟨2,by omega,by omega,by omega⟩
  have eq : d = p+(d-p) := by omega
  have sum : (k+1)*d = (k+1)*p+(k+1)*(d-p) := by rw [← Nat.mul_add,← eq]
  exact ⟨p,d-p,eq,Nat.mul_pos (by omega) pos,Nat.mul_pos (by omega) (by omega),by omega,by omega⟩

theorem tripleCost (hk : 3 ≤ k) (ok : threshold k ≤ d) (A B C : Flag n) :
    ∃ w, w.length = (k+1)*d+2 ∧ Delivers k d (vote A B C) w := by
  by_cases rem : ((k+1)*d)%3 = 0
  · exact ⟨_,tripleRule hk rem A B C⟩
  obtain ⟨p,q,rfl,hp,hq,rp,rq⟩ := splitGap ok rem
  exact ⟨_,doubleRule hk hp hq rp rq A B C⟩

theorem binary (hk : 3 ≤ k) (hd : 0 < d) (lo : F empty = false) (hi : F full = true) :
    Premium k d F ↔ Two F ∨ Three F ∧ threshold k ≤ d := by
  refine ⟨Premium.required hk hd lo hi,?_⟩
  rintro (⟨a,b,eq⟩ | ⟨⟨a,b,c,eq⟩,cost⟩)
  · rw [funext eq]
    exact (dualRule hk hd a b).2.premium
  obtain ⟨w,_,h⟩ := tripleCost hk cost (gate a) (gate b) (gate c)
  rw [funext eq]
  exact h.premium

end Pinwheel.Collective.Colors
