import Pinwheel.Collective.WaitClock

/-! A repeated high guard acts as a pipeline stage. A successful
raw test at t produces a two-clock release starting at t+4.
The last success instead releases the pin and completes. -/
namespace Pinwheel.Collective.Filter

open Program.StreamingReady Pipeline Comparison

def check : Guard := {mask := 3, expected := 3}
def op : Instruction := .stream {highPins := held} (some check)
abbrev Node (a : Nat) := History a op

variable {a t i j n u : Nat} {h : Node a}

def sense (h : Node a) (t : Nat) := check.matches (h.input t).rawInputs
def out (h : Node a) (t : Nat) := !(h.state t).pins.enabled[0]

def At (s : State a) (ph : Phase) (n : Nat) :=
  s.current = op ∧ s.pc = 0 ∧ s.phase = ph ∧ s.remaining.toNat = n ∧
  s.countdown = 0 ∧ s.pins = if ph = .waiting ∨ ph = .high then held else {}

def Armed (h : Node a) (t n : Nat) := At (h.state (t+2)) .waiting n
def Fell (h : Node a) (t : Nat) :=
  (h.state t).phase.busy ∧ (h.state (t+1)).phase = .completed
def Quiet (h : Node a) (t u : Nat) :=
  ∀ i, t ≤ i → i < u → (h.input i).command ≠ 3

theorem words : encode op = 0x403c000010000001#64 ∧ encode .halt = 2#64 := by
  decide +kernel

theorem poll (ok : Armed h t n) :
    At (h.state (t+3)) (if sense h t then .high else .waiting) n := by
  obtain ⟨row, pc, ph, rem, cd, pins⟩ := ok
  rw [ticking h (t := t+2) (by simp [ph, Phase.busy])]
  cases active : sense h t
  all_goals simp [sense, check] at active
  all_goals simp [At, clock, engine, ph, row, pc, rem, cd, pins, op, State.waitReady,
    sampling, check, active, Instruction.guard, Instruction.isStream, State.enterHigh,
    State.captureData, Instruction.cell, WaitLimit.expires, WaitLimit.poll]

private theorem rewind (ok : At (h.state t) .high (n+2)) :
    At (h.state (t+1)) .boundary (n+1) := by
  obtain ⟨row, pc, ph, rem, cd, pins⟩ := ok
  rw [ticking h (by simp [ph, Phase.busy])]
  have diff := BitVec.toNat_sub_of_le (x := (h.state t).remaining) (y := 1#16)
    (by change 1 ≤ (h.state t).remaining.toNat; omega)
  simp [At, clock, engine, ph, row, pc, rem, cd, op, Instruction.isStream, Instruction.cell,
    State.lastCell, Program.Streaming.Cell.basePins, held, diff]

private theorem reserve (ok : At (h.state t) .boundary n) : At (h.state (t+1)) .low n := by
  obtain ⟨row, pc, ph, rem, cd, pins⟩ := ok
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [At, clock, engine, ph, row, pc, rem, op, State.canReserve, State.txReady, State.rxReady,
    Instruction.isStream, Instruction.cell, State.lastCell, Program.Streaming.Cell.basePins,
    Program.Streaming.Cell.dataPins]

private theorem back (ok : At (h.state t) .low n) : At (h.state (t+1)) .waiting n := by
  obtain ⟨row, pc, ph, rem, cd, pins⟩ := ok
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [At, clock, engine, ph, row, pc, rem, cd, op, State.highPins, State.lastCell,
    Instruction.isStream, Instruction.guard, Instruction.hasHighGuard, Instruction.cell, check,
    Program.Streaming.Cell.basePins, Program.Streaming.Cell.dataPins, held, WaitLimit.initialCountdown]

theorem off (ok : Armed h t n) : out h (t+2) = false := by
  rw [out, ok.2.2.2.2.2]
  rfl

theorem miss (ok : Armed h t n) (no : sense h t = false) : Armed h (t+1) n := by
  have step := poll ok
  rw [no, if_neg (by decide)] at step
  exact step

theorem waitUntil (ok : Armed h t n) (le : t ≤ u)
    (no : ∀ i, t ≤ i → i < u → sense h i = false) : Armed h u n := by
  induction le
  · exact ok
  rename_i u le ih
  exact miss (ih fun i a b => no i a (by omega)) (no _ le (by omega))

theorem hit (ok : Armed h t (n+2)) (yes : sense h t) :
    out h (t+3) = false ∧ out h (t+4) ∧ out h (t+5) ∧ Armed h (t+4) (n+1) := by
  have s := poll ok
  rw [if_pos yes] at s
  have b := rewind s
  have d := reserve b
  refine ⟨?_, ?_, ?_, back d⟩
  · rw [out, s.2.2.2.2.2]; rfl
  · rw [out, b.2.2.2.2.2]; rfl
  rw [out, d.2.2.2.2.2]; rfl

private theorem fetch (ok : At (h.state t) .high 1) :
    Fetch (h.state (t+1)) 1 ∧ (h.state (t+1)).pins = {} := by
  obtain ⟨row, pc, ph, rem, cd, pins⟩ := ok
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [Fetch, clock, engine, ph, row, pc, rem, cd, op, Instruction.isStream, Instruction.cell,
    State.lastCell, Program.Streaming.Cell.basePins]

theorem last (ok : Armed h t 1) (yes : sense h t) (guarded : Quiet h (t+5) u) :
    out h (t+3) = false ∧ Fell h (t+4) ∧ ∀ i, t+4 ≤ i → i ≤ u → out h i := by
  have s := poll ok
  rw [if_pos yes] at s
  obtain ⟨cut, pins⟩ := fetch s
  obtain ⟨rest, done⟩ := halts cut rfl
  refine ⟨?_, ⟨by simp [cut.1, Phase.busy], done⟩, ?_⟩
  · rw [out, s.2.2.2.2.2]; rfl
  intro i lo hi
  by_cases atEnd : i = t+4
  · subst i; rw [out, pins]; rfl
  have quiet := idleAfter (h := h) (f := i) (Or.inl done) rest
    (fun j a b => guarded j a (by omega)) (by omega)
  rw [out, quiet.1]; rfl

theorem drain (ok : Armed h t (n+1))
    (yes : ∀ i, i ≤ n → sense h (t+4*i))
    (guarded : Quiet h (t+4*(n+1)+1) u) :
    out h (t+3) = false ∧ Fell h (t+4*(n+1)) ∧
    ∀ i, t+4+4*i ≤ u → out h (t+4+4*i) := by
  induction n generalizing t
  · obtain ⟨off, stop, glow⟩ := last ok (yes 0 (Nat.zero_le _)) guarded
    exact ⟨off, stop, fun i hu => glow _ (by omega) hu⟩
  rename_i n ih
  obtain ⟨off, on1, _, more⟩ := hit ok (yes 0 (Nat.zero_le _))
  have rest (i : Nat) (bound : i ≤ n) : sense h (t+4+4*i) := by
    rw [show t+4+4*i = t+4*(i+1) by omega]; exact yes _ (by omega)
  rw [show t+4*(n+1+1) = t+4+4*(n+1) by omega] at guarded ⊢
  obtain ⟨_, stop, glow⟩ := ih more rest guarded
  refine ⟨off, stop, ?_⟩
  intro i
  cases i
  · exact fun _ => on1
  rename_i i
  rw [show t+4+4*(i+1) = t+4+4+4*i by omega]
  exact glow i

end Pinwheel.Collective.Filter
