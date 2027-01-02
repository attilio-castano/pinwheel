import Pinwheel.Program.StreamingHostExecution

/-! How quickly can the public quad frontend remove RX words?
Keep SCK, select, opcode, status and host pacing arbitrary. Exclude a
reset between accepted pops. The potential measures the least work
left before another pop can be attempted. -/
namespace Pinwheel.Collective.Rate
open Pinwheel.Program.Streaming.Host

def regular (s : State) :=
  s.active = true → s.phase = 0 ∧ s.reading = s.ready

def remaining (n : Nat) (s : State) :=
  2 * (n - s.count.toNat) - (if s.sckPrev then 0 else 1)

/-- A fresh response + request needs 105 + 89 edges and an admission.
An existing transfer has already begun, with the stop still due. -/
def distance (s : State) : Nat :=
  if s.phase = 0 then
    if s.active then
      if s.reading then 91 + remaining 52 s else 2 + remaining 44 s
    else if s.ready then 195 else 90
  else if s.phase = 1 then 1
  else if s.phase = 2 then if s.rxPending then 0 else 245
  else if s.phase = 3 then 244
  else if s.phase = 4 then 195 + (48 - s.crcCount.toNat)
  else 0

variable (s : State) (i : Input)

private theorem advance (on : i.initialize = false) (active : s.active = true)
    (n : Nat) : remaining n s ≤ remaining n (step i s) + 1 := by
  simp [remaining, step, State.startingFrame, State.taking, on, active]
  cases s.sckPrev <;> cases i.sck <;> simp
  all_goals try omega
  split
  · split
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    omega
  omega

private theorem shifting (on : i.initialize = false) (active : s.active = true)
    (old : regular s) (keep : s.closing i = false) :
    regular (step i s) ∧ distance s ≤ distance (step i s) + 1 := by
  obtain ⟨ph,read⟩ := old active
  have stays : (step i s).active = true ∧ (step i s).phase = 0 ∧
      (step i s).reading = s.ready ∧ (step i s).ready = s.ready := by
    simp [step, on, State.startingFrame, active, ph, State.closingRequest, State.closingReadExact,
    State.finishingCRC, keep, read]
  obtain ⟨a,b,c,d⟩ := stays
  simp [regular, distance, a, b, c, d, active, ph, read]
  have h := advance s i on active 52
  have g := advance s i on active 44
  split <;> omega

private theorem closing (on : i.initialize = false) (active : s.active = true)
    (old : regular s) (close : s.closing i = true) :
    regular (step i s) ∧ distance s ≤ distance (step i s) + 1 := by
  obtain ⟨ph,read⟩ := old active
  cases ready : s.ready
  · have limit : remaining 44 s ≤ 88 := by
      unfold remaining
      omega
    simp [regular, distance, step, on, State.startingFrame, active, ph, close, read, ready,
    State.closingReadExact, State.closingRequest, State.finishingCRC]
    by_cases dup : s.duplicate = true
    · simp [dup]
      omega
    by_cases valid : s.closingCode = 0#4
    · have full : s.count = 44#7 := by
        apply Classical.byContradiction
        intro h
        simp [State.closingCode, h] at valid
      simp [dup, valid, remaining, full]
    simp [dup, valid]
    omega
  have limit : remaining 52 s ≤ 104 := by
    unfold remaining
    omega
  simp [regular, distance, step, on, State.startingFrame, active, ph, close, read, ready,
    State.closingReadExact, State.closingRequest, State.finishingCRC]
  by_cases exactRead : s.count = 52#7
  · simp [exactRead, remaining]
  simp [exactRead]
  omega

private theorem waiting (on : i.initialize = false) (active : s.active = false)
    (ph : s.phase = 0#3) : regular (step i s) ∧ distance s ≤ distance (step i s) + 1 := by
  cases h : s.startingFrame i <;> cases r : s.ready <;> cases k : i.sck <;>
    simp [regular, distance, step, on, h, State.closing, State.closingRequest,
      State.closingReadExact, State.finishingCRC, active, ph, r, k, remaining]

private theorem processing (on : i.initialize = false) (active : s.active = false)
    (ph : s.phase ≠ 0#3) : regular (step i s) ∧ distance s ≤ distance (step i s) + 1 := by
  have off : (step i s).active = false := by
    simp [step, State.startingFrame, State.closing, active, on, ph]
  refine ⟨by simp [regular, off], ?_⟩
  by_cases one : s.phase = 1#3
  · simp [distance, one]
  by_cases two : s.phase = 2#3
  · cases h : (s.stageDone || s.stageRejected i.status) <;> cases rx : s.rxPending <;>
      simp [distance, step, on, active, State.startingFrame, State.closingRequest, State.closing,
        h, State.stagedRX, State.admittingBulk, rx, two]
  by_cases three : s.phase = 3#3
  · simp [distance, step, on, active, three, State.closing, State.closingRequest]
  by_cases four : s.phase = 4#3
  · by_cases endCRC : s.crcCount = 47#6
    · simp [distance, step, on, active, State.closing, State.closingRequest, State.finishingCRC,
      State.startingFrame, endCRC, four]
    simp [distance, step, on, active, State.closing, State.closingRequest, State.finishingCRC,
    endCRC, four, BitVec.toNat_add]
    omega
  simp [distance, ph, one, two, three, four]

theorem progress (on : i.initialize = false) (old : regular s) :
    regular (step i s) ∧ distance s ≤ distance (step i s) + 1 := by
  cases a : s.active
  · by_cases ph : s.phase = 0#3
    · exact waiting s i on a ph
    exact processing s i on a ph
  cases close : s.closing i
  · exact shifting s i on a old close
  exact closing s i on a old close

theorem after_pop (on : i.initialize = false)
    (ok : regular s) (pop : s.stagedRX) :
    distance (step i s) = if i.status.rejected then 244 else 245 := by
  simp only [State.stagedRX, Bool.and_eq_true, beq_iff_eq] at pop
  have idle : s.active = false := by
    cases a : s.active
    · rfl
    have := (ok a).1
    simp [pop.1] at this
  cases bad : i.status.rejected <;> simp [distance, step, on, State.closing, State.closingRequest,
    State.stageDone, State.stageRejected, State.stagedRX, State.admittingBulk, pop.1, pop.2, bad, idle]

theorem due (pop : s.stagedRX) : distance s = 0 := by
  simp only [State.stagedRX, Bool.and_eq_true, beq_iff_eq] at pop
  simp [distance, pop.1, pop.2]

/-- Arbitrary frontend history in one power epoch. The input
includes the status from the simultaneous engine transition. -/
structure History where
  state : Nat → State
  input : Nat → Input
  initial : regular (state 0)
  powered : ∀ t, (input t).initialize = false
  next : ∀ t, state (t+1) = step (input t) (state t)

namespace History
variable (h : History)

theorem valid (t : Nat) : regular (h.state t) := by
  induction t
  · exact h.initial
  rename_i t ih
  rw [h.next]
  exact (progress _ _ (h.powered t) ih).1

theorem floor (t n : Nat) :
    distance (h.state t) ≤ distance (h.state (t+n)) + n := by
  induction n
  · simp
  rename_i n ih
  have one := (progress _ _ (h.powered (t+n)) (h.valid (t+n))).2
  rw [← h.next] at one
  rw [← Nat.add_assoc t n 1]
  omega

def pop (t : Nat) := (h.state t).stagedRX = true ∧ (h.input t).status.rejected = false

/-- Includes a rejected request followed by a recovery attempt. -/
theorem attempts {t u : Nat} (first : (h.state t).stagedRX) (later : t < u) (second : (h.state u).stagedRX) :
    t + (if (h.input t).status.rejected then 245 else 246) ≤ u := by
  have after := after_pop _ _ (h.powered t) (h.valid t) first
  have le := h.floor (t+1) (u-(t+1))
  rw [show t+1+(u-(t+1)) = u by omega, due _ second, h.next, after] at le
  cases r : (h.input t).status.rejected <;> simp [r] at le ⊢ <;> omega

/-- Applies even to nonstandard pin sequences. Only the first pop
has to be accepted. -/
theorem gap {t u : Nat} (first : h.pop t) (later : t < u) (second : (h.state u).stagedRX) :
    t + 246 ≤ u := by
  simpa only [first.2, Bool.false_eq_true, if_false] using h.attempts first.1 later second

end History
end Pinwheel.Collective.Rate
