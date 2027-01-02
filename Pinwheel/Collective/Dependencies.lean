import Pinwheel.Collective.Playback

/-! A sufficient set of raw samples for replaying an installed run.
Compute it on the original session. Any replacement signal that agrees
on the indicated bits preserves the drives and final state up to the
two sampling registers. -/
namespace Pinwheel.Collective.Playback
open Pinwheel.Program.StreamingReady

def guardBits (s : State a) : BitVec 2 :=
  if s.phase = .waiting then s.current.guard.mask else 0

def readBit (s : State a) : BitVec 2 :=
  if s.captures then 1 <<< s.current.cell.rxInput.val else 0

/-- Retain guard bits during polls, and the single selected input
only when it is actually captured. -/
def watched (s : State a) := guardBits s ||| readBit s

def samples (s : State a) (x y : BitVec 2) : State a :=
  {s with samplerFirst := x, samplerSecond := y}

def replace (s : Session.State a) (x y : BitVec 2) : Session.State a :=
  {s with core := samples s.core x y}

def agrees (s : State a) (y : BitVec 2) :=
  y &&& watched s = s.samplerSecond &&& watched s

variable {a : Nat} {s : State a} {x y : BitVec 2} {p : Program}

private theorem masks : ∀ a b g r : BitVec 2, a &&& (g ||| r) = b &&& (g ||| r) →
    a &&& g = b &&& g ∧ a &&& r = b &&& r := by
  decide +kernel

private theorem wait_same (eq : agrees s y) (wait : s.phase = .waiting) :
    (samples s x y).waitReady = s.waitReady := by
  have bits := (masks _ _ (guardBits s) (readBit s) eq).1
  simp only [guardBits, wait, if_true] at bits
  simp only [State.waitReady, Guard.matches, samples, bits]

private theorem captures_same (eq : agrees s y) :
    (samples s x y).captures = s.captures := by
  by_cases wait : s.phase = .waiting
  · rw [State.captures, wait_same eq wait]
    rfl
  simp [State.captures, samples, beq_eq_false_iff_ne.mpr wait]

private theorem captured_same (eq : agrees s y) (take : s.captures) :
    (samples s x y).capturedWord = s.capturedWord := by
  have bits := (masks _ _ (guardBits s) (readBit s) eq).2
  simp only [readBit, take, if_true] at bits
  have selected : ∀ (p q : BitVec 2) (k : Fin 2),
      p &&& (1 <<< k.val) = q &&& (1 <<< k.val) → p[k.val] = q[k.val] := by decide +kernel
  simp only [State.capturedWord, samples, selected _ _ _ bits]

private theorem engine_same (eq : agrees s y) :
    engine p (samples s x y) = samples (engine p s) x y := by
  have high : (samples s x y).enterHigh = samples s.enterHigh x y := by
    simp only [State.enterHigh, State.captureData, State.emittingCapture, captures_same eq]
    by_cases take : s.captures = true
    · rw [captured_same eq take]
      rfl
    simp only [take]
    rfl
  cases ph : s.phase <;> simp only [engine, show (samples s x y).phase = s.phase from rfl, ph, high] <;> try rfl
  · rw [show (samples s x y).pc = s.pc from rfl]
    cases p.fetch s.pc.toNat
    · rfl
    rename_i op
    cases op <;> try rfl
    rw [show (samples s x y).remaining = s.remaining from rfl]
    cases s.remaining == 0 <;> rfl
  · rw [show (samples s x y).canReserve = s.canReserve from rfl]
    cases s.canReserve <;> rfl
  · rw [show (samples s x y).countdown = s.countdown from rfl,
      show (samples s x y).current = s.current from rfl]
    cases s.countdown == 0 <;> cases s.current.hasHighGuard <;> rfl
  · rw [show (samples s x y).countdown = s.countdown from rfl]
    cases s.countdown == 0 <;> rfl
  · rw [wait_same eq ph, show (samples s x y).current = s.current from rfl,
      show (samples s x y).countdown = s.countdown from rfl]
    cases s.waitReady <;> cases s.current.isStream <;>
      cases s.current.guard.limit.expires s.countdown <;> rfl

private theorem push_same (eq : agrees s y) :
    (samples s x y).enginePush = s.enginePush := by
  have time : (samples s x y).timedOut = s.timedOut := by
    by_cases wait : s.phase = .waiting
    · rw [State.timedOut, wait_same eq wait]
      rfl
    simp [State.timedOut, samples, beq_eq_false_iff_ne.mpr wait]
  unfold State.enginePush
  rw [time]
  simp only [State.emittingCapture, captures_same eq]
  by_cases take : s.captures = true
  · rw [captured_same eq take]
    rfl
  simp [take]
  rfl

private theorem core_step (eq : agrees s y) (i : Input) (r : BitVec 2)
    (on : i.Runtime) :
    step p {i with rawInputs := r} (samples s x y) = samples (step p i s) r x := by
  unfold step
  rw [if_neg (show ¬ ({i with rawInputs := r} : Input).initialize = true by simp [on.1]),
    if_neg (show ¬ (({i with rawInputs := r} : Input).command == 15) = true from mt beq_iff_eq.mp on.2),
    if_neg (show ¬ i.initialize = true by simp [on.1]),
    if_neg (show ¬ (i.command == 15) = true from mt beq_iff_eq.mp on.2)]
  rw [show (samples s x y).canStart {i with rawInputs := r} = s.canStart i from rfl,
    show (samples s x y).canRelease {i with rawInputs := r} = s.canRelease i from rfl]
  split
  · rfl
  split
  · rfl
  unfold clock
  rw [push_same eq, engine_same eq]
  rfl

private theorem session_step (t : Session.State a) (i : Session.Pins)
    (eq : agrees t.core y) (r : BitVec 2) (on : (t.command i).runtime.Runtime) :
    (replace t x y).step p false {i with rawInputs := r} =
      replace (t.step p false i) r x := by
  exact congrArg (Session.State.mk (t.step p false i).host) (core_step (p := p) (x := x) eq _ r on)

abbrev Mask := BitVec 2

/-- At the head is the mask applied to the current second sample,
then to the current first sample, then to the first raw input. -/
def history (p : Program) (s : Session.State 1) : List Session.Pins → List Mask
  | [] => [0,0]
  | i :: ins => watched s.core :: history p (s.step p false i) ins

def substitute (old fresh mask : Mask) := (old &&& mask) ||| (fresh &&& ~~~mask)

def vary : List Session.Pins → List Mask → (Nat → Mask) → List Session.Pins
  | [], _, _ => []
  | pins, [], _ => pins
  | i :: ins, m :: ms, f =>
    {i with rawInputs := substitute i.rawInputs (f 0) m} ::
      vary ins ms (fun j => f (j+1))

def Result.sampled (q : Result) (x y : Mask) :=
  {q with final := replace q.final x y}

theorem history_size (p : Program) (t : Session.State 1) (pins : List Session.Pins) :
    (history p t pins).length = pins.length + 2 := by
  induction pins generalizing t
  · rfl
  rename_i i ins ih
  simp [history, ih]

private theorem change (pins : List Session.Pins) (t : Session.State 1)
    (m n : Mask) (ms : List Mask) (f : Nat → Mask)
    (run : (scan p t pins).runtime)
    (valid : history p t pins = m :: n :: ms)
    (first : x &&& n = t.core.samplerFirst &&& n)
    (second : y &&& m = t.core.samplerSecond &&& m) :
    ∃ a b, scan p (replace t x y) (vary pins ms f) = (scan p t pins).sampled a b := by
  induction pins generalizing t x y m n ms f
  · exact ⟨x,y,rfl⟩
  rename_i i ins ih
  simp only [history, List.cons.injEq] at valid
  obtain ⟨rfl, rest⟩ := valid
  simp only [scan, Bool.and_eq_true] at run
  have runtime : (t.command i).runtime.Runtime := by
    have legal := run.1
    simp only [Playback.legal, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at legal
    exact ⟨legal.1.1.1, legal.1.1.2⟩
  cases ms
  · have len := congrArg List.length rest
    simp [history_size] at len
  rename_i k tail
  have regs := step_samples p t.core _ runtime
  let value := substitute i.rawInputs (f 0) k
  have keep : value &&& k = (t.step p false i).core.samplerFirst &&& k := by
    rw [show (t.step p false i).core.samplerFirst = i.rawInputs from regs.1]
    have rule : ∀ old fresh mask, substitute old fresh mask &&& mask = old &&& mask := by decide +kernel
    exact rule _ _ _
  have prior : x &&& n = (t.step p false i).core.samplerSecond &&& n := by
    rw [show (t.step p false i).core.samplerSecond = t.core.samplerFirst from regs.2, first]
  obtain ⟨a,b,h⟩ := ih _ n k tail (fun j => f (j+1)) run.2 rest keep prior
  refine ⟨a, b, ?_⟩
  rw [vary, scan, session_step t i second value runtime, h]
  rfl

def required (p : Program) (s : Session.State 1) (pins : List Session.Pins) :=
  (history p s pins).drop 2

/-- Fresh inputs at all unwatched positions are arbitrary. The
session may contain stalls, timeouts and bulk host actions. Ordinary
runtime commands exclude reprogramming and reset. The final sampler
slots are intentionally unspecified. -/
theorem unchanged (pins : List Session.Pins) (t : Session.State 1) (f : Nat → Mask)
    (run : (scan p t pins).runtime) :
    ∃ a b, scan p t (vary pins (required p t pins) f) = (scan p t pins).sampled a b := by
  have size := history_size p t pins
  unfold required
  rcases eq : history p t pins with _ | ⟨m, _ | ⟨n, ms⟩⟩
  · simp [eq] at size
  · simp [eq] at size
  exact change pins t m n ms f run eq (x := t.core.samplerFirst) (y := t.core.samplerSecond) rfl rfl

end Pinwheel.Collective.Playback
