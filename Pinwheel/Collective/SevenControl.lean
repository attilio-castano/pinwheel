import Pinwheel.Collective.SevenPort

/-! The raw bit hidden in a capture never changes a later
drive. Two extra clocks of lookahead recover the phase where it
can first matter. Removing two recent observations recovers the
actual output pins without giving the drive any lookahead. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady
open Record (Voter Net Log)
open Record.Net (Gate control bits view)

variable {a : Nat} {W : Type}
  {g h : Log W} {s r : Record.State W}

namespace Port

variable (c : Port a W)

def Same (g h : Log W) :=
  control c.data c.aux c.save g = control c.data c.aux c.save h

variable {c} {s' r' : Record.State W}

theorem Same.tail (eq : c.Same (s :: g) (r :: h)) : c.Same g h :=
  (List.cons.inj eq).2

theorem Same.observation (eq : c.Same (s :: g) (r :: h)) (off : Open c.program) :
    Seen (c.look g) (c.raw s) (c.raw r) := by
  have pair := Prod.mk.inj (List.cons.inj eq).1
  by_cases on : c.save g s = true
  · exact (c.once g).observe off (c.other pair.2) (save_stream on)
  have first := pair.1
  rw [if_neg on] at first
  split at first
  · contradiction
  rw [c.raw_eq (Option.some.inj first) pair.2]
  exact fun _ => rfl

theorem Same.future (eq : c.Same g h) (off : Open c.program) :
    blank (c.look g) = blank (c.look h) := by
  induction g generalizing h
  · cases h
    · rfl
    contradiction
  rename_i s g ih
  cases h
  · contradiction
  rename_i r h
  have step := (eq.observation off).control c.program
  change blank (tick c.program (c.look g) (c.raw s)) =
    blank (tick c.program (c.look h) (c.raw r))
  rw [step,←tick_blank,ih eq.tail,tick_blank]

theorem Same.next (eq : c.Same g h) (off : Open c.program) (v : s c.aux = r c.aux) :
    c.save g s = c.save h r := by
  have same := (c.once g).gates off (c.other v)
  change c.save g s = gate (blank (c.look g)) (c.raw r) at same
  rw [eq.future off] at same
  exact same

theorem Same.pins (eq : c.Same g h) (off : Open c.program) :
    (c.run g).pins = (c.run h).pins := by
  cases g <;> cases h
  · rfl
  · contradiction
  · contradiction
  rename_i s g r h
  have tail := eq.tail
  cases g <;> cases h
  · unfold run
    rw [List.map_cons,List.map_cons,List.map_nil,first,first]
    rfl
  · contradiction
  · contradiction
  unfold run
  simp only [List.map_cons,shift]
  have z := congrArg State.pins (tail.tail.future off)
  exact z

end Port

end Pinwheel.Collective.Seven.Machine
