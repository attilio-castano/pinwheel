import Pinwheel.Collective.ColorsPaint

/-! A pair that starts on the last flag of a segment still needs a
miss in the following segment. Pass the obligation to the continuation. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {A B C P : Flag n} {α β γ ρ : Bool}

def Ready (k : Nat) (ρ : Bool) (u : List Bool) :=
  Quiet k u ∧ (ρ = true → ∃ v, u = false::v)

def carry (ρ : Bool) (u : List Bool) := if ρ then true::u else u

theorem pairBefore (hk : 3 ≤ k) (ok : Quiet k u) (head : ∃ v, u = false::v) :
    Quiet k (true::true::u) := by
  obtain ⟨v,rfl⟩ := head
  exact Quiet.pair hk (Quiet.after (u := []) hk ok)

theorem Ready.pending (hk : 3 ≤ k) (ready : Ready k ρ u) :
    Quiet k (carry ρ (ρ::u)) := by
  cases ρ
  · exact Quiet.miss hk ready.1
  exact pairBefore hk ready.1 (ready.2 rfl)

theorem inactive (m : Nat) (a : A.val x = false) (b : B.val x = false) :
    ∃ z, read (paint m A B C P) x ++ u = false::z := by
  cases m
  · exact ⟨u,by simp [paint,read,a]⟩
  rename_i m
  exact ⟨read (paint m B C P B) x ++ u,by simp [paint,read,overlay,a,b]⟩

theorem spaced (hk : 3 ≤ k) (low : majority (A.val x) (B.val x) (C.val x) = false)
    (prev : P.val x = true → C.val x = true)
    (ready : Ready k (finish m (P.val x) (A.val x) (B.val x) (C.val x)) u) :
    Quiet k (carry (P.val x) (read (paint m P A B C) x ++ u)) := by
  induction m generalizing P A B C
  · exact Ready.pending hk ready
  rename_i m ih
  have tail := ih ((majorityRotate _ _ _).trans low) (P := A) (fun h => h) ready
  change Quiet k (carry (P.val x)
    ((P.val x || A.val x) :: (read (paint m A B C A) x ++ u)))
  cases hp : P.val x
  · rw [Bool.false_or]
    cases ha : A.val x
    · rw [ha] at tail
      exact Quiet.miss hk tail
    rw [ha] at tail
    exact tail
  have zero : A.val x = false ∧ B.val x = false := by unfold majority at low; grind
  rw [zero.1] at tail
  exact pairBefore hk tail (inactive m zero.1 zero.2)

theorem readyEnd (hk : 3 ≤ k) (ρ : Bool) : Ready k ρ [false] := by
  exact ⟨⟨rotates hk,by simp [laps]⟩,fun _ => ⟨[],rfl⟩⟩

theorem spacing (hk : 3 ≤ k) (low : majority (A.val x) (B.val x) (C.val x) = false)
    (ready : Ready k (finish m false (A.val x) (B.val x) (C.val x)) u) :
    Quiet k (read (segment m A B C) x ++ u) := by
  exact spaced hk low (P := const false) (m := m) (by simp [const]) ready

theorem cheapSegment (hk : 3 ≤ k) (m : Nat)
    (low : majority (A.val x) (B.val x) (C.val x) = false) : Short k (read (segment m A B C) x) := by
  exact spacing hk low (readyEnd hk _)

theorem readyStart (hk : 3 ≤ k) (hm : 0 < m)
    (low : majority (A.val x) (B.val x) (C.val x) = false) :
    Ready k (B.val x) (read (segment m A B C) x ++ [false]) := by
  refine ⟨cheapSegment hk m low,?_⟩
  intro yes
  have off : A.val x = false := by unfold majority at low; grind
  cases m
  · omega
  rename_i m
  obtain ⟨v,eq⟩ := firstColor m A B C x
  exact ⟨v++[false],by rw [eq,off]; rfl⟩

end Pinwheel.Collective.Colors
