import Pinwheel.Collective.FlowReturnAssigned

/-! All jobs covered gives the next date at the end of the list. -/
namespace Pinwheel.Collective.Flow.Return

open Duplex

variable {ι : Type} {g : List ι} {p q : States ι} {w : List (Action ι)}
  {u v : Action ι} {i : ι} {j : Nat}
open Line

variable {k d : Nat} {delay : ι → Nat}

def charges (g : List ι) (u : Action ι) (w : List (Action ι)) (delay : ι → Nat) :=
  Signal.set g (Signal.label g (u::w.map retire)) delay

def idle (g : List ι) (u : Action ι) (w : List (Action ι)) (j : Nat) :=
  ¬used (play g (next g u initial) w).words j

theorem size : (play g p w).words.length = w.length := by
  induction w generalizing p
  · rfl
  rename_i u w ih
  simp [play,ih]

theorem past (e : w.length ≤ j) : idle g u w j := by
  rintro ⟨a,m,_⟩
  rw [List.getElem?_eq_none (by rwa [size])] at m
  contradiction

theorem presence (head : u.keep = Duplex.full) (keep : Kept w) (o : Once w) (z : Named g w)
    (wire : ∀ i ∈ g, delay i ≤ d) :
    Present d (charges g u w delay) (1+j) ↔ ¬idle g u w j := by
  have support : Present d (charges g u w delay) (1+j) ↔
      ∃ i ∈ g, Signal.label g (u::w.map retire) i = j+1 := by
    rw [Nat.add_comm 1]
    constructor
    · rintro ⟨a,⟨i,m,y,_⟩,_⟩
      exact ⟨i,m,y⟩
    rintro ⟨i,m,y⟩
    exact ⟨delay i,⟨i,m,y,rfl⟩,wire i m⟩
  rw [support]
  rcases Nat.lt_or_ge j w.length with e|e
  · simp [dates head keep o e,idle]
  have y := past (g:=g) (u:=u) e
  simp only [y,not_true,iff_false]
  rintro ⟨i,key,x⟩
  have b := z.terminal (u:=u) keep key
  omega

theorem select (head : u.keep = Duplex.full) (keep : Kept w) (o : Once w) (z : Named g w)
    (wire : ∀ i ∈ g, delay i ≤ d) (h : Least (idle g u w) k) :
    Pick false d 1 (charges g u w delay) k := by
  constructor
  · simpa [sense,presence head keep o z wire] using h.1
  intro j e
  simpa [sense,presence head keep o z wire] using h.2 j e

theorem finite (g : List ι) (u : Action ι) (w : List (Action ι)) :
    ∃ k ≤ w.length, Least (idle g u w) k := by
  have e := past (g:=g) (u:=u) (w:=w) (Nat.le_refl _)
  obtain ⟨k,h⟩ := Line.least e
  exact ⟨k,h.first e,h⟩

end Pinwheel.Collective.Flow.Return
