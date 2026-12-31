import Pinwheel.Collective.ColorsStarts

/-! For any price that takes two values, each contributing block
alone separates the two classes. It may have a smaller price gap. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}

def Split (F : SetOf n → Bool) (G : SetOf n → Nat) :=
  ∀ x, G x = if F x then G full else 0

def Separates (k : Nat) (F : SetOf n → Bool) (w : Word n) :=
  Block k w ∧ Split F (turns k w)

def Premium (k d : Nat) (F : SetOf n → Bool) :=
  Counts k (fun x => if F x then (d : Int) else 0)

def Portion (k : Nat) (F : SetOf n → Bool) (G : SetOf n → Nat) :=
  (∀ x, G x ≤ G full) ∧ (Split F G → 0 < G full →
    ∃ w, Separates k F w ∧ turns k w full ≤ G full)

theorem Portion.add (p : Portion k F G) (q : Portion k F H) :
    Portion k F (fun x => G x + H x) := by
  refine ⟨fun x => Nat.add_le_add (p.1 x) (q.1 x),?_⟩
  intro split pos
  have each (x) : G x = (if F x then G full else 0) ∧ H x = (if F x then H full else 0) := by
    have := p.1 x
    have := q.1 x
    have eq : G x + H x = (if F x then G full + H full else 0) := split x
    cases e : F x <;> simp [e] at eq ⊢ <;> omega
  change 0 < G full + H full at pos
  by_cases left : 0 < G full
  · obtain ⟨v,a,b⟩ := p.2 (fun x => (each x).1) left
    exact ⟨v,a,by dsimp; omega⟩
  obtain ⟨v,a,b⟩ := q.2 (fun x => (each x).2) (by omega)
  exact ⟨v,a,by dsimp; omega⟩

theorem portion (hk : 3 ≤ k) (safe : Safe k w) (le : turns k w empty = 0) :
    Portion k F (turns k w) := by
  apply blocks hk (P := Portion k F) _ _ _ safe le
  · exact ⟨fun _ => Nat.le_refl _,fun _ h => absurd h (Nat.lt_irrefl _)⟩
  · exact fun w b _ => ⟨topLargest k w,fun h _ => ⟨w,⟨b,h⟩,Nat.le_refl _⟩⟩
  exact fun _ _ => Portion.add

theorem Premium.readout (hk : 3 ≤ k) (low : F empty = false) (high : F full = true)
    (h : Premium k d F) :
    ∃ w, (∀ x, Returns k (read w x)) ∧ Split F (turns k w) ∧ turns k w full = d := by
  obtain ⟨w,_,ok⟩ := (finite hk).mp h
  have eq (x) : turns k w x = if F x then d else 0 := by
    have price := (ok x).2
    cases e : F x <;> simp [low,e] at price ⊢ <;> omega
  have pos : turns k w full = d := by rw [eq,high]; rfl
  exact ⟨w,fun x => (ok x).1,fun x => by rw [pos,eq],pos⟩

theorem Premium.increasing (hd : 0 < d) (h : Premium k d F) : Increasing F := by
  obtain ⟨w,b,ok⟩ := h
  intro x y s win
  have eq : unite x y = y := by
    funext i
    have := s i
    simp [unite]; grind
  have le := turnsMore k w x y
  rw [eq] at le
  have a := (ok x).2
  have c := (ok y).2
  cases bad : F y
  · simp [win,bad] at a c
    unfold turns at le
    omega
  rfl

theorem Premium.block (hk : 3 ≤ k) (hd : 0 < d)
    (lo : F empty = false) (hi : F full = true) (h : Premium k d F) :
    ∃ w, Separates k F w ∧ turns k w full ≤ d := by
  obtain ⟨w,ok,fixed,last⟩ := h.readout hk lo hi
  have safe : Safe k w := fun x => (ok x).seq (rotates hk)
  have e : turns k w empty = 0 := by rw [fixed empty,lo]; rfl
  rw [← last] at hd ⊢
  exact (portion (F := F) hk safe e).2 fixed hd

theorem Separates.cheap (h : Separates k F w) (loss : F x = false) : Short k (read w x) := by
  refine ⟨h.1.1 x,?_⟩
  rw [closeLaps]
  change turns k w x = _
  rw [h.2 x,loss]; rfl

theorem Separates.rich (hk : 3 ≤ k) (h : Separates k F w) (win : F x = true) :
    Rich k (read w x) := by
  have pos := h.1.2.2
  have len := blockWidth hk h.1
  have eq : laps k 0 (read w x) = turns k w full := (h.2 x).trans (if_pos win)
  exact ⟨⟨h.1.1 x,by rw [width,eq]; omega⟩,by omega,by rw [width,eq]; omega⟩

end Pinwheel.Collective.Colors
