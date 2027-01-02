import Pinwheel.Collective.SevenSense

/-! A second START can have different transfer tags, sampler stages,
queues and idle pins. Fix the raw inputs first. This lemma works for
every installed program, with the host silent after START. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

variable {a : Nat} {s : State a} {h : List (BitVec 2)}

def stamp (r : State a) (g t : BitVec 16) : State a :=
  {r with generation := g, transfer := t}

def launch (count g : BitVec 16) (x : BitVec 2) : Input :=
  {start count x with expectedGeneration := g}

def resume (p : Program) (s : State a) (count : BitVec 16) : List (BitVec 2) → State a
  | [] => s
  | x :: h => step p (if h.isEmpty then launch count s.generation x else idle x)
      (resume p s count h)

def Free (s : State a) := s.phase = .free ∧ s.transfer ≠ 65535#16

theorem stamp_engine (p : Program) (s : State a) (g t) :
    engine p (stamp s g t) = stamp (engine p s) g t := by
  have go : (stamp s g t).canReserve = s.canReserve := rfl
  have ready : (stamp s g t).waitReady = s.waitReady := rfl
  simp only [engine,go,ready,show (stamp s g t).phase = s.phase from rfl,
    show (stamp s g t).pc = s.pc from rfl,show (stamp s g t).current = s.current from rfl,
    show (stamp s g t).remaining = s.remaining from rfl,
    show (stamp s g t).countdown = s.countdown from rfl]
  cases s.phase <;> dsimp only
  all_goals first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

theorem stamp_step (p : Program) (s : State a) (g t x) :
    step p (idle x) (stamp s g t) = stamp (step p (idle x) s) g t := by
  rw [idle_eq,idle_eq,stamp_engine]
  rfl

theorem Free.accept (ok : Free s) (count x) :
    s.canStart (launch count s.generation x) = true := by
  simp [State.canStart,launch,ok.1,ok.2]

theorem Free.first (ok : Free s) (p count x) :
    resume p s count [x] = stamp (fill (beginAt a p count) x s.samplerFirst)
      s.generation (s.transfer+1) := by
  change step p (launch count s.generation x) s = _
  unfold step
  rw [ok.accept]
  rfl

theorem fresh_fetch (a : Nat) (p count x) :
    tick p (beginAt a p count) x = tick p (beginAt a p count) 0 := by
  apply Seen.tick_eq
  · intro wait
    contradiction
  intro _ save
  contradiction

theorem Free.same (ok : Free s) (p count x y h) :
    resume p s count (x::y::h) =
      stamp (actual a p count (x::y::h)) s.generation (s.transfer+1) := by
  induction h generalizing x y
  · rw [resume,ok.first,shift,ahead]
    change step p (idle x) _ = _
    rw [stamp_step,move,fresh_fetch]
  rename_i z h ih
  rw [resume,actual,ih]
  exact stamp_step ..

theorem Free.again (ok : Free s) (p count) (len : 2 ≤ h.length) :
    resume p s count h = stamp (actual a p count h) s.generation (s.transfer+1) := by
  obtain _|⟨x,(_|⟨y,h⟩)⟩ := h
  · contradiction
  · contradiction
  exact ok.same ..

theorem idle_free (p : Program) (x) (s : State a) (free : s.phase = .free) :
    step p (idle x) s = fill s x s.samplerFirst := by
  rw [idle_eq]
  simp only [latch,engine,State.enginePop,State.enginePush,State.timedOut,
    State.emittingCapture,State.captures,free]
  simp [show (Phase.free == Phase.low) = false from rfl,
    show (Phase.free == Phase.waiting) = false from rfl,
    show (Phase.free == Phase.boundary) = false from rfl]
  rfl

end Pinwheel.Collective.Seven.Machine
