import Pinwheel.Collective.ColorsFirst

/-! In the first whole turn the two early pairs cannot miss. The late
pair has already missed once and must wait a whole turn to miss again. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {p h : Nat}
variable {r' : Nat}

def Breaks (k : Nat) (w : Word n) (j l : SetOf n) (b : Nat) :=
  1 ≤ b ∧ Holes (read w (unite j l)) 1 ((k+1)*b+2)

theorem Breaks.up (br : Breaks k w j l r) (lo : 2 ≤ p) (le : p ≤ (k+1)*r+1)
    (size : p ≤ w.length) : pulse (read w (unite j l)) p = true := by
  rw [br.2 p (by omega) (by rwa [width])]
  omega

theorem Complete.alone (t : Complete F i j l) (h : Separates k F w)
    (br : Breaks k w j l r) (size : (k+1)*r+2 ≤ w.length) :
    pulse (read w i) ((k+1)*r+2) = true := by
  have miss := br.2 ((k+1)*r+2) (by omega) (by rwa [width])
  have any := t.covers h (by omega) size
  rw [pulseUnion,Bool.or_eq_true] at miss
  grind

theorem Complete.interior (hk : 3 ≤ k) (t : Complete F i j l) (h : Separates k F w)
    (first : Leads w i) (br : Breaks k w j l r) : Inside w i j l (k+1) := by
  intro p lo le
  have post := Nat.mul_le_mul_left (k+1) br.1
  have size := (h.rich hk t.bc).long
  rw [width] at size
  refine ⟨?_,?_,br.up lo (by omega) (by omega)⟩
  · exact (h.rich hk t.ab).front hk (bigger w (Five.left _ _) _ first) p (by omega) le
  exact (h.rich hk t.ac).front hk (bigger w (Five.left _ _) _ first) p (by omega) le

theorem Complete.one (hk : 3 ≤ k) (t : Complete F i j l) (h : Separates k F w)
    (first : Leads w i) (one : turns k w full = 1) : (k+1)%3 = 0 := by
  obtain ⟨len,r,a,b,holes⟩ := t.fromFirst hk h first one
  have eq : r = 1 := by omega
  subst r
  have br : Breaks k w j l 1 := ⟨a,holes⟩
  have last := t.alone h br (by omega)
  exact rhythmEnd hk (h.cheap t.a) (h.cheap t.b) (h.cheap t.c)
    (t.interior hk h first br) first (by omega) (by simpa using last)

theorem noBreak (hk : 3 ≤ k) (h : Separates k F w) (first : Leads w i)
    (two : turns k w full = 2) (middle : pulse (read w i) (k+2) = true)
    (last : pulse (read w i) ((k+1)*2+2) = true) (high : F (unite i j) = true) :
    read w (unite i j) = on w.length := by
  have fee : laps k 0 (read w (unite i j)) = 2 := by
    change turns k w (unite i j) = 2
    rw [h.2 _,high,if_pos rfl,two]
  rw [Nat.mul_comm (k+1) 2] at last
  have eq := (h.rich hk high).span hk fee (bigger w (Five.left _ _) _ first)
    (bigger w (Five.left _ _) _ middle) (bigger w (Five.left _ _) _ last)
  rwa [width] at eq

theorem Complete.two (hk : 3 ≤ k) (t : Complete F i j l) (h : Separates k F w)
    (first : Leads w i) (two : turns k w full = 2) : (k+1)%3 ≠ 1 := by
  intro phase
  obtain ⟨len,r,a,b,holes⟩ := t.fromFirst hk h first two
  have br : Breaks k w j l r := ⟨a,holes⟩
  have up := rhythm hk (h.cheap t.a) (h.cheap t.b) (h.cheap t.c)
    (t.interior hk h first br) first (p := k) (by omega) (by omega)
  obtain ⟨middle,off⟩ := (h.cheap t.a).pair hk up
  by_cases eq : r = 1
  · subst r
    have yes := t.alone h br (by omega)
    simp [off] at yes
  have eq : r = 2 := by omega
  subst r
  have last := t.alone h br (by omega)
  have ab := noBreak hk h first two middle last t.ab
  have ac := noBreak hk h first two middle last t.ac
  have all : Inside w i j l ((k+1)*2) := by
    intro p lo le
    refine ⟨?_,?_,br.up lo (by omega) (by omega)⟩
    · rw [ab,signalRun]; omega
    rw [ac,signalRun]; omega
  have := rhythmEnd hk (h.cheap t.a) (h.cheap t.b) (h.cheap t.c) all first len last
  omega

end Pinwheel.Collective.Colors
