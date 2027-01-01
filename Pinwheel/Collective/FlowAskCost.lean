import Pinwheel.Collective.FlowCalendarCost

/-! The exact equivalence for messages in the other direction.
The calendars are now at the decoder. -/
namespace Pinwheel.Collective.Flow.Meeting

open Screen (Mask nobody everybody seen)
open Library

variable {ι α : Type} {p d b : Nat} {P : Choice.Rule ι}
  {name : ι → Fin p} {fields : α → List (Field ι)}
  {i : Fin p} {j : Fin d} {a z : α}
  {u v : Fin d → Bool} {board : Matrix p d}

def team (P : Choice.Rule ι) (name : ι → Fin p) (fields : α → List (Field ι))
    (a : α) (i : Fin p) := ∃ j, elected P fields a j = true ∧ name j = i

def SomeOne (u : Fin d → Bool) := ∃ j, u j = true

def Same (P : Choice.Rule ι) (name : ι → Fin p)
    (fields : α → List (Field ι)) (a : α) (u : Fin d → Bool) (z : α) (v : Fin d → Bool) :=
  ∀ board, response P name fields board a u = response P name fields board z v

theorem accept : response P name fields board a u = true ↔
    ∃ j, u j = true ∧ ∀ i, team P name fields a i → board i j = false := by
  simp [response,success,calendarOf,Silence.feasible,Silence.accepts,←Bool.not_eq_true,
    Screen.seen_iff,team,elected,P.full _]

theorem Same.opens (e : Same P name fields a u z v) :
    SomeOne u ↔ SomeOne v := by
  have k := congrArg (· = true) (e fun _ _ => false)
  simpa [accept,SomeOne] using k

theorem Same.elected (e : Same P name fields a u z v) (hu : SomeOne u) :
    team P name fields a = team P name fields z := by
  funext i
  have k := congrArg (· = true) (e fun r _ => r == i)
  rw [accept,accept] at k
  have hv := e.opens.mp hu
  apply propext
  simp only [beq_eq_false_iff_ne] at k
  grind [SomeOne]

theorem Same.dates (e : Same P name fields a u z v) (hu : SomeOne u)
    (t : ∃ i, team P name fields a i) : u = v := by
  funext j
  have k := congrArg (· = true) (e fun _ h => h != j)
  rw [accept,accept,←e.elected hu] at k
  apply Bool.eq_iff_iff.mpr
  simp only [bne_eq_false_iff_eq] at k
  grind

theorem same_iff : Same P name fields a u z v ↔
    (SomeOne u ↔ SomeOne v) ∧
    (SomeOne u → team P name fields a = team P name fields z ∧
      ((∃ i, team P name fields a i) → u = v)) := by
  constructor
  · exact fun e => ⟨e.opens,fun h => ⟨e.elected h,e.dates h⟩⟩
  rintro ⟨k,b⟩ x
  apply Bool.eq_iff_iff.mpr
  rw [accept,accept]
  by_cases h : SomeOne u
  · obtain ⟨e,t⟩ := b h
    rw [←e]
    by_cases r : ∃ i, team P name fields a i
    · rw [t r]
    grind [SomeOne]
  grind [SomeOne]

end Pinwheel.Collective.Flow.Meeting
