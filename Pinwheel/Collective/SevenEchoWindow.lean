import Pinwheel.Collective.SevenEchoTail

/-! Fanout with two different contracts. Agreement on a mixed
message needs a common fault observation. Once all senders share
a value, any contact in the next window suffices. -/
namespace Pinwheel.Collective.Seven

namespace Echo
open Program.StreamingReady

variable {I : Type} {side : I → Side} {bad x jam : I → Bool} {d : Bool}
  {a f t l r u : Nat} {k : Fin 256} {raw : BitVec 2}

/-- Only the public output of each good chip is needed. -/
structure Buses (side : I → Side) (bad : I → Bool) where
  drive : ∀ i, bad i = false → Nat → Pins

def Window (g : Buses side bad) (l r : Nat) (x : I → Bool) : Prop :=
  ∀ i good t, l ≤ t → t ≤ r → g.drive i good t = wire (x i)

def value (bad x jam : I → Bool) (i : I) := if bad i then jam i else x i

def Buses.taps (g : Buses side bad) (times : I → Nat) (jam : I → Bool) (i : I) :=
  if good : bad i = false then (g.drive i good (times i)).enabled[0] else jam i

/-- Contacts can be at different times within a valid drive interval.
The vector jam can also vary between contacts, if the caller permits it.
Keep exactly the observation consumed by the guard. In particular, either
pin order is legal. An ordered Sample still suffices by Sample.read. -/
def Contact (g : Buses side bad) (l r : Nat) (jam : I → Bool) (raw : BitVec 2) : Prop :=
  ∃ times, (∀ i, bad i = false → l ≤ times i ∧ times i ≤ r) ∧
    (test.matches raw = true ↔ Both side (g.taps times jam))

variable {g : Buses side bad}

theorem Window.read (active : Window g l r x) (tap : Contact g l r jam raw) :
    test.matches raw = true ↔ Both side (value bad x jam) := by
  obtain ⟨times, legal, obs⟩ := tap
  have eq : g.taps times jam = value bad x jam := by
    funext i
    by_cases hi : bad i = false
    · obtain ⟨lo, hi'⟩ := legal i hi
      have pins := active i hi _ lo hi'
      cases y : x i <;> simp [Buses.taps, value, hi, pins, y, wire]
    simp [Buses.taps, value, hi]
  rw [eq] at obs
  exact obs

theorem Window.copy (active : Window g l r (fun _ => d))
    (split : Split side bad) (tap : Contact g l r jam raw) : test.matches raw = d := by
  exact split.valid (x := fun _ => d) (fun i good => by simp [value, good])
    (active.read tap) d (fun _ _ => rfl)

/-- For example, one further participant can consume the answer with
the two-row guard. It drives neither of the original buses. -/
theorem Window.listener {b : Ballot} (active : Window g l r (fun _ => d))
    (split : Split side bad) {listener : Device a b} (start : Seven.Start listener f)
    (tap : Contact g l r jam (listener.input (f+2+b.extra.val)).rawInputs)
    (after : f+2+b.extra.val+5 ≤ u) (safe : NoRelease listener (f+2+b.extra.val+3) u) :
    Local (listener.state u) d := by
  rw [← active.copy split tap]
  exact (start.record rfl after safe).2.2

end Echo

end Pinwheel.Collective.Seven
