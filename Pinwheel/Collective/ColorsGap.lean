import Pinwheel.Collective.ColorsBreaks

/-! Cost of recognizing two out of three independent roles. The lower
bound holds even with unbounded width and arbitrary masks. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}

def threshold (k : Nat) :=
  if (k+1)%3 = 0 then 1 else if (k+1)%3 = 2 then 2 else 3

theorem triangleCost (hk : 3 ≤ k) (hd : 0 < d) (lo : F empty = false)
    (t : Triangle F) (p : Premium k d F) : threshold k ≤ d := by
  obtain ⟨G,pr,bottom,top,i,j,l,all⟩ := complete t lo hd p
  obtain ⟨w,h,le⟩ := pr.block hk hd bottom top
  obtain ⟨x,y,z,chosen,first⟩ := all.leader hk h
  have positive := h.1.2.2
  have one := chosen.one hk h first
  have two := chosen.two hk h first
  unfold threshold
  split
  · omega
  split <;> omega

theorem Premium.required (hk : 3 ≤ k) (hd : 0 < d) (lo : F empty = false)
    (hi : F full = true) (p : Premium k d F) : Two F ∨ Three F ∧ threshold k ≤ d := by
  rcases twoOrThree hk hd lo hi p with a | ⟨b,t⟩
  · exact Or.inl a
  exact Or.inr ⟨b,triangleCost hk hd lo t p⟩

end Pinwheel.Collective.Colors
