import Pinwheel.Collective.SensorBody

/-! Compose the suffix backwards from HALT. An extra gain pulse
shifts the rest by 12 clocks. The first guard samples one clock
before the FETCH that installed it. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

structure Tail (h : Device a p) (xs : List Bool) (t w : Nat) (pattern : Nat → Bool) : Prop where
  result : Result h (t+w) xs
  pins : ∀ i, (h.state (t+i)).pins = out (pattern i)

def short (w i : Nat) := decide (i < w)
def more (pattern : Nat → Bool) (i : Nat) :=
  if i < 8 then true else if i < 12 then false else pattern (i-12)

variable {a t u n i k : Nat} {p : Program} {s : State a} {h : Device a p}
  {j : BitVec 7} {xs : List Bool} {b : Book} {z : Pins} {w : Nat} {pattern : Nat → Bool}

theorem close (cut : Cut (h.state (t+1)) j 0 (.queued xs))
    (start : (h.state (t+1)).pins = out true) (base : p.idle = out false)
    (row : p.fetch j.toNat = some finish) (end0 : p.fetch (j+1).toNat = some .halt)
    (len : w ≤ 11) (miss : ∀ i, t ≤ i → i < t+w → raw h i = false)
    (hit : raw h (t+w) = true) :
    Tail h xs (t+1) (w+3) (short (w+3)) := by
  have left : Credit (.misses 11) 11 (t+w-t) := Or.inr (by change t+w-t ≤ 11; omega)
  obtain ⟨last,drive⟩ := cut.wait (z:=out true) (g:=high (.misses 11)) row (Nat.le_add_right t w) left
    (by simpa only [rising] using miss) (by rwa [rising])
  have done := last.halt end0
  rw [show t+w+3+1=t+1+(w+3) by omega] at done
  refine ⟨done,?_⟩
  intro i
  unfold short
  by_cases live : i < w+3
  · rw [decide_eq_true live]
    cases i
    · exact start
    exact drive _ (by omega) (by omega)
  rw [decide_eq_false live,done.idle _ (by omega),base]

theorem extend (cut : Cut (h.state t) j 0 (.queued xs))
    (start : (h.state t).pins = out true) (row : p.fetch j.toNat = some select.op)
    (next : Cut (h.state (t+12)) (j+1) 0 (.queued xs) →
      (h.state (t+12)).pins = out true → Tail h xs (t+12) w pattern) :
    Tail h xs t (12+w) (more pattern) := by
  obtain ⟨⟨lo,hi⟩,after,first⟩ := cut.pulse row rfl
  have tail := next after first
  constructor
  · rw [← Nat.add_assoc]
    exact tail.result
  intro i
  unfold more
  split
  · cases i
    · exact start
    exact lo _ (by omega) (show t+_ < t+1+5+2 by omega)
  split
  · exact hi _ (show t+1+5+2 ≤ t+_ by omega) (show t+_ < t+1+11 by omega)
  rw [show t+i=t+12+(i-12) by omega]
  exact tail.pins _

theorem bPattern : more (short 3) = level .b32 := by
  funext i
  simp only [more, short, level]
  split <;> try split
  all_goals grind

theorem aPattern : more (level .b32) = level .a64 := by
  funext i
  simp only [more,level]
  split <;> try split
  all_goals grind

end Pinwheel.Collective.Sensor
