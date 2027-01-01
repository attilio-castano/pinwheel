import Pinwheel.Collective.SubscriptionTernary

/-! Every integer point on the line from 405 ordinary users to 360
with options for everyone. All these constructions have identical widths. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {g : Nat}

def seats (g : Nat) := (unused 3 5 4 (reservedNames g)).length

def homes (g : Nat) : Fin (seats g) → Name := primary 3 5 4 (reservedNames g)

def alternates (g : Nat) : Fin (seats g) → Name := second 3 5 4 (reservedNames g)

def phone (g : Nat) (p : Fin (seats g) → Bool) :=
  program 3 5 (homes g) (alternates g) p (homes g)

theorem packed (g : Nat) : Pack 3 5 4 (reservedNames g) := by
  have y := List.take_sublist g centers
  exact ⟨fun _ e => shape (y.subset e),separated.sublist y⟩

theorem held_names (h : g ≤ 45) : (reservedNames g).length = g := by
  rw [reservedNames,List.length_take,forty_five,Nat.min_eq_left h]

theorem book (g : Nat) : Book 3 5 (homes g) (alternates g) := by
  exact (packed g).book

theorem population (h : g ≤ 45) : seats g + g = 405 := by
  have p := (packed g).population
  rw [held_names h] at p
  exact p

theorem curve (h : g ≤ 45) :
    (∀ p : Fin (seats g) → Bool, Isolates (phone g p) ∧ widths (phone g p) = grid 3 5) ∧
    seats g + g = 405 ∧ volunteers (phone g (fun _ => true)) = 8*g := by
  refine ⟨fun p => ⟨(book g).dial_one p,dial_price⟩,population h,?_⟩
  have t := (packed g).room
  rw [held_names h] at t
  exact t

theorem full (p : Fin (seats 45) → Bool) :
    seats 45 = 360 ∧ Isolates (phone 45 p) ∧
    volunteers (phone 45 (fun _ => true)) = 360 := by
  obtain ⟨t,m,s⟩ := curve (g:=45) (by decide)
  exact ⟨by omega,(t p).1,s⟩

end Pinwheel.Collective.Subscription
