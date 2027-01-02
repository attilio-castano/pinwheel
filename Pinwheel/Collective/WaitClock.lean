import Pinwheel.Collective.Pulse

/-! A timing rule for an unbounded drive-wait. If the instruction
is fetched at f+1, the first eligible raw input is at f. The
output holds from f+2 through the next fetch, including that edge. -/
namespace Pinwheel.Collective.Pipeline

open Program.StreamingReady Comparison

variable {a f t : Nat} {p : Program} {h : Execution a p}
variable {j : BitVec 7} {g : Guard} {x : Pins} {n : BitVec 16}

def Match (h : Execution a p) (g : Guard) (f t : Nat) : Prop :=
  f ≤ t ∧ g.matches (h.input t).rawInputs ∧
    ∀ i, f ≤ i → i < t → g.matches (h.input i).rawInputs = false

private def Paused (s : State a) (j : BitVec 7) (g : Guard) (x : Pins) (n : BitVec 16) :=
  s.phase = .waiting ∧ s.pc = j ∧ s.current = .driveWait x g ∧ s.pins = x ∧ s.remaining = n

structure WaitRun (h : Execution a p) (j : BitVec 7) (x : Pins)
    (n : BitVec 16) (f t : Nat) : Prop where
  fetch : Fetch (h.state (t+3)) (j+1)
  drive : ∀ i, f+2 ≤ i → i ≤ t+3 → (h.state i).pins = x
  count : (h.state (t+3)).remaining = n

private theorem pause (cut : Fetch (h.state (f+1)) j)
    (row : p.fetch j.toNat = some (.driveWait x g)) (n₀ : (h.state (f+1)).remaining = n) :
    Paused (h.state (f+2)) j g x n := by
  rw [ticking h (t := f+1) (by simp [cut.1, Phase.busy])]
  simp [Paused, clock, engine, cut.1, cut.2, n₀, row]

private theorem extend (start : Paused (h.state (t+2)) j g x n)
    (safe : g.limit = .unbounded) (miss : g.matches (h.input t).rawInputs = false) :
    Paused (h.state (t+3)) j g x n := by
  obtain ⟨ph, pc, op, pins, rem⟩ := start
  rw [ticking h (t := t+2) (by simp [ph, Phase.busy])]
  simp [Paused, clock, engine, ph, pc, op, pins, rem, State.waitReady, Instruction.guard,
    sampling, miss, safe, WaitLimit.expires]

private theorem fire (start : Paused (h.state (t+2)) j g x n)
    (hit : g.matches (h.input t).rawInputs) :
    Fetch (h.state (t+3)) (j+1) ∧ (h.state (t+3)).pins = x ∧ (h.state (t+3)).remaining = n := by
  obtain ⟨ph, pc, op, pins, rem⟩ := start
  rw [ticking h (t := t+2) (by simp [ph, Phase.busy])]
  simp [Fetch, clock, engine, ph, pc, op, pins, rem, State.waitReady, Instruction.guard,
    sampling, hit, Instruction.isStream]


theorem waitThrough (cut : Fetch (h.state (f+1)) j)
    (row : p.fetch j.toNat = some (.driveWait x g)) (safe : g.limit = .unbounded)
    (le : f ≤ t) (none : ∀ i, f ≤ i → i < t → g.matches (h.input i).rawInputs = false) :
    (h.state (t+2)).phase = .waiting ∧ (h.state (t+2)).pc = j ∧
    (h.state (t+2)).current = .driveWait x g ∧ (h.state (t+2)).pins = x ∧
    (h.state (t+2)).remaining = (h.state (f+1)).remaining := by
  induction le
  · exact pause cut row rfl
  rename_i i low ih
  exact extend (ih (fun j lo hi => none j lo (by omega))) safe (none i low (by omega))

theorem waitRun (cut : Fetch (h.state (f+1)) j)
    (row : p.fetch j.toNat = some (.driveWait x g)) (safe : g.limit = .unbounded)
    (first : Match h g f t) : WaitRun h j x (h.state (f+1)).remaining f t := by
  obtain ⟨le, hit, before⟩ := first
  have holds : ∀ i, f ≤ i → i ≤ t →
      Paused (h.state (i+2)) j g x (h.state (f+1)).remaining := by
    intro i lo hi
    exact waitThrough cut row safe lo fun k left right => before _ left (by omega)
  obtain ⟨e, pin, count⟩ := fire (holds t le (Nat.le_refl _)) hit
  refine ⟨e, ?_, count⟩
  intro i lower upper
  by_cases eq : i = t+3
  · exact eq.symm ▸ pin
  rw [show i = i-2+2 by omega]
  exact (holds (i-2) (by omega) (by omega)).2.2.2.1

theorem delay (cut : Fetch (h.state (f+1)) j)
    (row : p.fetch j.toNat = some (.driveWait x {})) :
    WaitRun h j x (h.state (f+1)).remaining f f := by
  apply waitRun cut row rfl
  simp [Match, Guard.matches]

theorem idleAfter (atRest : (h.state t).phase = .completed ∨ (h.state t).phase = .free)
    (idle : (h.state t).pins = p.idle)
    (no : ∀ j, t ≤ j → j < f → (h.input j).command ≠ 3) (le : t ≤ f) :
    (h.state f).pins = p.idle ∧ ((h.state f).phase = .completed ∨ (h.state f).phase = .free) := by
  induction le
  · exact ⟨idle, atRest⟩
  rename_i i low ih
  obtain ⟨pin, rest⟩ := ih fun j l u => no _ l (by omega)
  have quiet := no i low (by omega)
  obtain ⟨cold, warm⟩ := h.runtime i
  rw [h.transition]
  simp only [step, cold, Bool.false_eq_true, if_false, Bool.and_eq_true, beq_iff_eq,
    warm, quiet, false_and]
  split
  · simp [State.release]
  rcases rest with ph | ph <;> simp [clock, engine, ph, pin]

end Pinwheel.Collective.Pipeline
