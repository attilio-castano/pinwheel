import Pinwheel.Collective.ColorsSpacing

/-! Select the order of colors so a segment always starts with A
and, whenever the length permits, ends with B. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {A B C P : Flag n} {α β γ ρ : Bool}

def bridge (m : Nat) (A B C : Flag n) :=
  if m%3 = 0 then segment m A C B else segment m A B C

def endpoint (m : Nat) (α β : Bool) := if m%3 = 1 then α else β

theorem bridgeLength (m : Nat) (A B C : Flag n) : (bridge m A B C).length = m+1 := by
  unfold bridge
  split <;> apply painted

theorem terminal (hm : 0 < m) (α β γ : Bool) :
    (if m%3 = 0 then finish m false α γ β else finish m false α β γ) = endpoint m α β := by
  cases m
  · omega
  simp only [lastColor,endpoint]
  repeat' (first | split | rfl | omega)

theorem bridgeHigh (hm : 0 < m) (hi : majority (A.val x) (B.val x) (C.val x) = true) :
    read (bridge m A B C) x = A.val x :: (on (m-1) ++ [endpoint m (A.val x) (B.val x)]) := by
  unfold bridge
  rw [← terminal hm _ _ (C.val x)]
  split
  · exact filled hm ((majorityFlip _ _ _).trans hi)
  exact filled hm hi

theorem bridgeLow (hk : 3 ≤ k) (hm : 0 < m)
    (low : majority (A.val x) (B.val x) (C.val x) = false)
    (ready : Ready k (endpoint m (A.val x) (B.val x)) u) :
    Quiet k (read (bridge m A B C) x ++ u) := by
  unfold bridge
  rw [← terminal hm _ _ (C.val x)] at ready
  split
  · rename_i eq
    rw [if_pos eq] at ready
    exact spacing hk ((majorityFlip _ _ _).trans low) ready
  rename_i ne
  rw [if_neg ne] at ready
  exact spacing hk low ready

theorem bridgeStart (hk : 3 ≤ k) (hm : 0 < m)
    (low : majority (A.val x) (B.val x) (C.val x) = false) :
    Ready k (B.val x) (read (bridge m A B C) x ++ [false]) := by
  refine ⟨bridgeLow hk hm low (readyEnd hk _),?_⟩
  intro yes
  have off : A.val x = false := by unfold majority at low; grind
  cases m
  · omega
  rename_i m
  unfold bridge
  split
  · obtain ⟨v,eq⟩ := firstColor m A C B x
    exact ⟨v++[false],by rw [eq,off]; rfl⟩
  exact (readyStart hk hm low).2 yes

end Pinwheel.Collective.Colors
