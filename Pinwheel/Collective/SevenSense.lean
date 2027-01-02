import Pinwheel.Collective.SevenIsolate

/-! Each edge has two input observations. For control we
need just the guard result in WAIT. For the entire state we also
need the selected bit on an actual receive event. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

variable {a : Nat} {p : Program} {s r : State a}
  {x y z : BitVec 2} {g h : List (BitVec 2)}

def erase (hide : Bool) (s : State a) : State a :=
  if hide then blank (fill s 0 0) else fill s 0 0

def Data (s : State a) (x y : BitVec 2) (hide : Bool) :=
  hide = false → gate s x = true →
    x[s.current.cell.rxInput.val] = y[s.current.cell.rxInput.val]

variable {hide : Bool}

theorem Seen.gates (same : Seen s x y) : gate s x = gate s y := by
  by_cases waiting : s.phase = .waiting
  · have eq : (fill s 0 x).waitReady = (fill s 0 y).waitReady := same waiting
    unfold gate State.captures
    rw [eq]
    rfl
  have skip : (s.phase == Phase.waiting) = false := by cases ph : s.phase <;> first | rfl | contradiction
  simp [gate, State.captures,fill,skip]

theorem Seen.expiry (same : Seen s x y) :
    (fill s 0 x).timedOut = (fill s 0 y).timedOut := by
  by_cases waiting : s.phase = .waiting
  · have eq : (fill s 0 x).waitReady = (fill s 0 y).waitReady := same waiting
    unfold State.timedOut
    rw [eq]
    rfl
  have skip : (s.phase == Phase.waiting) = false := by cases ph : s.phase <;> first | rfl | contradiction
  simp [State.timedOut,fill,skip]

theorem Data.word (eq : Data s x y hide) (on : hide = false)
    (save : gate s x = true) :
    (fill s 0 x).capturedWord = (fill s 0 y).capturedWord := by
  simp only [State.capturedWord,fill,eq on save]
  rfl

theorem Data.enter (eq : Data s x y hide) (same : Seen s x y) :
    erase hide (fill s 0 x).enterHigh = erase hide (fill s 0 y).enterHigh := by
  have hit : (fill s 0 y).captures = (fill s 0 x).captures := same.gates.symm
  simp only [State.enterHigh,State.captureData,State.emittingCapture,hit]
  by_cases save : (fill s 0 x).captures = true
  · cases hide
    · rw [eq.word rfl save]
      rfl
    rfl
  simp only [save]
  rfl

theorem Seen.present (same : Seen s x y) :
    (fill s 0 x).enginePush.isSome = (fill s 0 y).enginePush.isSome := by
  have hit : (fill s 0 x).captures = (fill s 0 y).captures := same.gates
  simp only [State.enginePush,apply_ite Option.isSome]
  simp only [State.emittingCapture,same.expiry,hit]
  rfl

theorem Data.chunk (eq : Data s x y false) (same : Seen s x y) :
    (fill s 0 x).enginePush = (fill s 0 y).enginePush := by
  have hit : (fill s 0 y).captures = (fill s 0 x).captures := same.gates.symm
  simp only [State.enginePush,State.emittingCapture,same.expiry,hit]
  by_cases save : (fill s 0 x).captures = true
  · rw [eq.word rfl save]
    rfl
  simp only [save]
  rfl

theorem Data.engine_eq (p : Program) (eq : Data s x y hide) (same : Seen s x y) :
    erase hide (engine p (fill s 0 x)) = erase hide (engine p (fill s 0 y)) := by
  have go : (fill s 0 x).canReserve = s.canReserve := rfl
  have go' : (fill s 0 y).canReserve = s.canReserve := rfl
  simp only [engine,go,go',show ∀ z, (fill s 0 z).phase = s.phase from fun _ => rfl,
    show ∀ z, (fill s 0 z).pc = s.pc from fun _ => rfl,
    show ∀ z, (fill s 0 z).current = s.current from fun _ => rfl,
    show ∀ z, (fill s 0 z).countdown = s.countdown from fun _ => rfl,
    show ∀ z, (fill s 0 z).remaining = s.remaining from fun _ => rfl]
  cases ph : s.phase <;> dsimp only
  case waiting =>
    have ready : (fill s 0 x).waitReady = (fill s 0 y).waitReady := same ph
    rw [ready]
    split <;> split <;> first | exact eq.enter same | cases hide <;> rfl
  case low =>
    split
    · split
      · cases hide <;> rfl
      have e := congrArg (fun r => {r with pins := s.highPins}) (eq.enter same)
      cases hide <;> exact e
    cases hide <;> rfl
  all_goals cases hide <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

theorem Seen.tick_eq (same : Seen s x y)
    (eq : Data s x y false) (p : Program) : tick p s x = tick p s y := by
  have next : fill (engine p (fill s 0 x)) 0 0 = fill (engine p (fill s 0 y)) 0 0 :=
    eq.engine_eq p same
  rw [simpleTick,simpleTick,next]
  simp only [latch,eq.chunk same]
  rfl

theorem Seen.control (same : Seen s x y) (p : Program) :
    blank (tick p s x) = blank (tick p s y) := by
  have eq : Data s x y true := by intro bad; contradiction
  have next : blank (fill (engine p (fill s 0 x)) 0 0) =
      blank (fill (engine p (fill s 0 y)) 0 0) := eq.engine_eq p same
  have mem := paint_tick (fill s 0 x).rx (fill s 0 y).rx _ _ rfl same.present
  rw [simpleTick,simpleTick,latch_data,latch_data,next,mem]
  rfl

end Pinwheel.Collective.Seven.Machine
