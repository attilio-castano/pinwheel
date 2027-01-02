import Pinwheel.Collective.SevenSense

/-! Compare successful executions, omitting the two
live sampler fields and the residual budget in WAIT. A miss
either makes normal completion impossible or changes no other
information. A hit forgets the residual budget. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

variable {a : Nat} {p : Program} {s r : State a}
  {x y z : BitVec 2} {g h : List (BitVec 2)}

def trim (s : State a) : State a :=
  {s with
    samplerFirst := 0, samplerSecond := 0,
    countdown := if s.phase = .waiting then 0 else s.countdown}

def event (s : State a) (x : BitVec 2) : List Bool :=
  (fill s 0 x).rxEvent

theorem trim_phase (s : State a) : (trim s).phase = s.phase := rfl

theorem phase_eq (p : Program) (s : State a) (x : BitVec 2) :
    (tick p s x).phase = (engine p (fill s 0 x)).phase := rfl

theorem kept (end' : s.phase = .completed) (p : Program) (x) :
    tick p s x = fill s 0 0 ∧ event s x = [] := by
  have ph : (fill s 0 x).phase = .completed := end'
  rw [simpleTick]
  simp only [event,engine,ph,latch,State.enginePop,State.enginePush,State.timedOut,
    State.emittingCapture,State.captures,State.rxEvent]
  simp [show (Phase.completed == Phase.low) = false from rfl,
    show (Phase.completed == Phase.waiting) = false from rfl,
    show (Phase.completed == Phase.boundary) = false from rfl]
  rfl

theorem expired (waiting : s.phase = .waiting) (miss : test s x = false)
    (late : s.current.guard.limit.expires s.countdown = true) (p : Program) :
    (tick p s x).phase = .fault := by
  have ph : (fill s 0 x).phase = .waiting := waiting
  have off : (fill s 0 x).waitReady = false := miss
  have tooLate : (fill s 0 x).current.guard.limit.expires (fill s 0 x).countdown = true := late
  simp only [phase_eq,engine,ph,off,tooLate,Bool.false_eq_true,↓reduceIte,State.timeoutFault]

theorem retry (waiting : s.phase = .waiting) (miss : test s x = false)
    (left : s.current.guard.limit.expires s.countdown = false) (p : Program) :
    trim (tick p s x) = trim s ∧ event s x = [] := by
  have ph : (fill s 0 x).phase = .waiting := waiting
  have off : (fill s 0 x).waitReady = false := miss
  have room : (fill s 0 x).current.guard.limit.expires (fill s 0 x).countdown = false := left
  rw [simpleTick]
  simp only [event,engine,ph,latch,State.enginePop,State.enginePush,State.timedOut,
    State.emittingCapture,State.captures,State.rxEvent,off,room]
  simp [trim,fill,waiting,show (Phase.waiting == Phase.low) = false from rfl,
    show (Phase.waiting == Phase.boundary) = false from rfl]
  exact ⟨rfl,rfl⟩

theorem hit (ready : s.phase = .waiting → test s x = true) (p : Program) :
    tick p (trim s) x = tick p s x ∧ event (trim s) x = event s x := by
  by_cases ph : s.phase = .waiting
  · have h : (fill s 0 x).waitReady = true := ready ph
    have j : (fill (trim s) 0 x).waitReady = true := ready ph
    rw [simpleTick,simpleTick]
    simp only [event,engine,h,j,latch,State.enginePop,State.enginePush,State.timedOut,
      State.emittingCapture,State.enterHigh,State.captureData,State.captures,State.rxEvent]
    simp [trim,fill,ph,State.capturedWord,show (Phase.waiting == Phase.low) = false from rfl,
      show (Phase.waiting == Phase.boundary) = false from rfl]
  have t : fill (trim s) 0 x = fill s 0 x := by simp [fill,trim,ph]
  simp only [tick,event,t,and_self]

end Pinwheel.Collective.Seven.Machine
