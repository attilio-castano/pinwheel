import Pinwheel.Collective.SensorPair

/-! A nominal table suffices inside each reader's envelope. Outside
it, an erroneous bit may still produce a legal answer. -/
namespace Pinwheel.Collective.Sensor

open Label

def Safe (r : Reader) (limit : Nat) :=
  ∀ x (e : Nat), e ≤ limit → r.word x e = r.word x 0

variable {limit e : Nat} {r : Reader} {x y : Label}

theorem unique (r : Reader) : Distinct (fun x => r.word x 0) := by
  intro x y
  cases r <;> cases x <;> cases y <;> decide +kernel

theorem stable : Safe r limit ↔ limit = 0 ∨ r = .wait ∨ r = .four ∧ limit ≤ 1 := by
  constructor
  · intro ok
    by_cases one : limit = 0
    · exact Or.inl one
    have a := ok odd 1 (by omega)
    have b := ok a64 1 (by omega)
    cases r
    case wait => exact Or.inr (Or.inl rfl)
    case four =>
      by_cases le : limit ≤ 1
      · exact Or.inr (Or.inr ⟨rfl,le⟩)
      have conflict := ok odd 2 (by omega)
      contradiction
    all_goals contradiction
  rintro (rfl|rfl|⟨rfl,h⟩) x e lo
  · rw [show e=0 by omega]
  · rfl
  have : e=0 ∨ e=1 := by omega
  rcases this with rfl|rfl
  · rfl
  cases x <;> decide +kernel

theorem decode (ok : Safe r limit) (lo : e ≤ limit) :
    r.word x e = r.word y 0 ↔ x = y := by
  rw [ok x e lo]
  exact ⟨unique r _ _,fun h => by rw [h]⟩

theorem aliases :
    Reader.three.word a64 1 = Reader.three.word b32 0 ∧
    Reader.early.word odd 1 = Reader.early.word even 0 ∧
    Reader.full.word a64 1 = Reader.full.word b32 0 ∧
    Reader.four.word odd 2 = Reader.four.word even 0 := by
  decide +kernel

theorem outside (y : Label) : Reader.four.word b32 2 ≠ Reader.four.word y 0 ∧
    Reader.four.word a64 2 ≠ Reader.four.word y 0 := by
  cases y <;> decide +kernel

end Pinwheel.Collective.Sensor
