import Pinwheel.Collective.CancelStrip

/-! After one instruction an untouched triangle still owes the same decision. Otherwise exactly one edge must have fired. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

abbrev Request (ι : Type) := ι → ι → ι → Prop
abbrev Seen (ι : Type) := ι → ι → Prop

def touched (u : Action ι) (x y : ι) := conflict u x y = true
def virgin (s : Seen ι) (x y z : ι) := ¬s x y ∧ ¬s y z ∧ ¬s z x
def grow (s : Seen ι) (u : Action ι) : Seen ι := fun x y => s x y ∨ touched u x y

def due (f : Request ι) (w : List (Action ι)) (x y z : ι) :=
  (first w x y z ∨ first w y z x ∨ first w z x y) ∧
  (f x y z → first w x y z)

def localOK (f : Request ι) (u : Action ι) (x y z : ι) :=
  (touched u x y → ¬touched u y z ∧ ¬touched u z x) ∧
  (touched u y z → ¬touched u z x) ∧
  (f x y z → ¬touched u y z ∧ ¬touched u z x)

variable {f : Request ι} {r d : Seen ι}

theorem touched_comm (u : Action ι) (i j : ι) : touched u i j ↔ touched u j i := by
  simp only [touched,conflict,Bool.or_comm]

theorem virgin_grow :
    virgin (grow r u) x y z ↔ virgin r x y z ∧ virgin (touched u) x y z := by
  unfold virgin grow
  grind

theorem sides (u : Action ι) (w : List (Action ι)) (x y z : ι) :
    first (u::w) x y z ↔
    ¬touched u y z ∧ ¬touched u z x ∧ (touched u x y ∨ first w x y z) := by
  have e := touched_comm u z x
  unfold first
  simp only [time]
  unfold touched at *
  split <;> split <;> split <;> simp_all <;> omega

theorem clause (f : Request ι) (u : Action ι) (w : List (Action ι)) (x y z : ι) :
    due f (u::w) x y z ↔ localOK f u x y z ∧ (virgin (touched u) x y z → due f w x y z) := by
  simp only [due,sides,virgin,localOK]
  grind

end Pinwheel.Collective.Cancel
