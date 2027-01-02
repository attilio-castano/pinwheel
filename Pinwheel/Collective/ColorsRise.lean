import Pinwheel.Collective.ColorsPulse

/-! A rise in a cheap row has width exactly two. A rise in an
expensive row cannot have that width. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
variable {p h : Nat}

def Rise (u : List Bool) (p : Nat) :=
  pulse u p = false ∧ pulse u (p+1) = true

def Short (k : Nat) (u : List Bool) := Quiet k (u++[false])

theorem shiftOne (p : Nat) (v : List Bool) : pulse (false::v) (p+1) = pulse v p := by
  cases p <;> rfl

theorem shiftThree (p : Nat) (v : List Bool) :
    pulse (true::true::false::v) (p+3) = pulse v p := by
  cases p <;> rfl

theorem Quiet.around (hk : 3 ≤ k) (low : Quiet k u) (yes : pulse u (p+1) = true) :
    (pulse u p = false ∧ pulse u (p+2) = true ∧ pulse u (p+3) = false) ∨
    (pulse u p = true ∧ pulse u (p+2) = false) := by
  generalize len : u.length = m
  induction m using Nat.strongRecOn generalizing p u
  rename_i m ih
  cases u
  · simp [pulse] at yes
  rename_i b u
  cases b
  · cases p
    · contradiction
    rename_i p
    rw [shiftOne] at yes
    simp only [show p+1+2 = p+2+1 by omega,show p+1+3 = p+3+1 by omega,shiftOne]
    exact ih u.length (by simp at len; omega) (Quiet.after (u := []) hk low) yes rfl
  obtain ⟨v,rfl⟩ := Quiet.next hk low
  cases p
  · exact Or.inl ⟨rfl,rfl,rfl⟩
  rename_i p
  cases p
  · exact Or.inr ⟨rfl,rfl⟩
  rename_i p
  cases p
  · contradiction
  rename_i p
  rw [show p+3+1 = p+1+3 by omega,shiftThree] at yes
  rw [show p+3+2 = p+2+3 by omega,shiftThree,shiftThree,shiftThree]
  exact ih v.length (by simp at len; omega) (Quiet.after (u := [true,true]) hk low) yes rfl

theorem Short.around (hk : 3 ≤ k) (low : Short k u) (yes : pulse u (p+1) = true) :
    (pulse u p = false ∧ pulse u (p+2) = true ∧ pulse u (p+3) = false) ∨
    (pulse u p = true ∧ pulse u (p+2) = false) := by
  simpa only [trailing] using Quiet.around hk low (p := p) (by rwa [trailing])

theorem Short.pair (hk : 3 ≤ k) (low : Short k u) (up : Rise u p) :
    pulse u (p+2) = true ∧ pulse u (p+3) = false := by
  have := low.around hk up.2
  unfold Rise at up
  grind

theorem Short.starts (hk : 3 ≤ k) (low : Short k u) (h : pulse u (p+1) = true)
    (g : pulse u (p+2) = true) : Rise u p := by
  have := low.around hk h
  unfold Rise
  grind

theorem Rise.conflict (hk : 3 ≤ k) (l : Short k (read w x)) (r : Short k (read w y))
    (both : Rich k (read w (unite x y))) (a : Rise (read w x) p) (b : Rise (read w y) p) : False := by
  have a' := (l.pair hk a).2
  have b' := (r.pair hk b).2
  have yes := continuity hk both.1 (Or.inr both.2.1) (p := p)
    (by simp [pulseUnion,a.1,b.1]) (by simp [pulseUnion,a.2])
  simp [pulseUnion,a',b'] at yes

end Pinwheel.Collective.Colors
