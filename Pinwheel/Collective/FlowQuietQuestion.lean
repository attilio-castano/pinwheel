import Pinwheel.Collective.FlowQuietRace

/-! One periodic stream realizes every question about four
addresses. A single circular interval may wrap through zero.
Only alternating masks need the shorter of the two periods
among the nonconstant functions. -/
namespace Pinwheel.Collective.Flow.Quiet

open Return

abbrev Mask := Fin 16

structure Pattern where
  size : Nat
  phase : Nat
  sinks : Nat
  deriving DecidableEq

def question (m : Mask) : Pattern :=
  let yes := m.val.testBit
  let size := if yes 0 == yes 2 && yes 1 == yes 3 then 2 else 4
  let keys := List.range size
  let phase := (keys.find? fun i => !yes i && yes ((i+size-1)%size)).getD 0
  ⟨size,phase,keys.countP fun i => !yes i⟩

namespace Pattern

def period (s : Pattern) := 9*s.size
def origin (s : Pattern) := 300-s.period+9*s.phase
def cycles (s : Pattern) := 1 + 252/s.period
def off (s : Pattern) (i : Nat) := decide (s.sinks ≤ (i+s.size-s.phase)%s.size)
def waveform (s : Pattern) (t : Nat) :=
  During t s.origin (s.period*s.cycles) ∧ (t-s.origin)%s.period < 9*s.sinks

variable {s : Pattern} {m : Mask} {t i j : Nat}

theorem valid : ∀ x, ((question x).size = 2 ∨ (question x).size = 4) ∧
    (question x).phase < (question x).size ∧ (question x).sinks ≤ (question x).size ∧
    ∀ k : Fin 4, (question x).off k = x.val.testBit k := by
  decide +kernel

theorem interval (size : s.size = 2 ∨ s.size = 4) (rot : s.phase < s.size)
    (hz : i < 4) (hj : j ≤ 6)
    (lo : 300 + 36*j + 9*i ≤ t) (hi : t < 309 + 36*j + 9*i) :
    (¬s.waveform t) ↔ s.off i := by
  unfold waveform During off origin cycles period
  rw [decide_eq_true_eq]
  rcases size with e|e <;> rw [e] at rot ⊢ <;> omega

theorem answers (y : Lag) (m : Mask) (hj : j ≤ 6) (hi : i ≤ 3)
    (lo : due j i ≤ t) (up : t ≤ due j i + 6) :
    (¬(question m).waveform (t-y.val)) ↔ m.val.testBit i := by
  obtain ⟨width,rot,_,h⟩ := valid m
  unfold due at lo up
  rw [interval width rot (show i<4 by omega) hj (by omega) (by omega)]
  exact iff_of_eq (congrArg (· = true) (h ⟨i,by omega⟩))

theorem response (l : Delays) (book : List Nat) (p : Join) (a b : Nat)
    (y : Lag) (m : Mask) :
    (¬(question m).waveform (reply l book p a b - y.val)) ↔
      p.answer a b book m := by
  have h := read (a:=a) (b:=b) l book p
  exact answers y m (p.found (a:=a) (b:=b)).1 (chosen book).1 h.2.2.1 h.2.2.2

end Pattern

end Pinwheel.Collective.Flow.Quiet
