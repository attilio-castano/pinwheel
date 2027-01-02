import Pinwheel.Program.StreamingReadyProgress

/-! A change of time coordinate for the actual Ready.step.
History is newest first. Move the clocked state forward two steps,
so the next decision uses the sample arriving now. Re-insert the
two pending inputs to recover every bit of the original state. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

variable {a : Nat} {p : Program} {s r : State a}
  {x y z : BitVec 2} {g h : List (BitVec 2)}

def start (count : BitVec 16) (x : BitVec 2) : Input :=
  {command := 3, expectedGeneration := 1, startCount := count, rawInputs := x}

def idle (x : BitVec 2) : Input := {rawInputs := x}

def fresh (a : Nat) : State a := {generation := 1}

def actual (a : Nat) (p : Program) (count : BitVec 16) : List (BitVec 2) → State a
  | [] => fresh a
  | x :: h => step p (if h.isEmpty then start count x else idle x) (actual a p count h)

def fill (s : State a) (x y : BitVec 2) : State a :=
  {s with samplerFirst := x, samplerSecond := y}

def tick (p : Program) (s : State a) (x : BitVec 2) : State a :=
  clock p (idle 0) (fill s 0 x)

def beginAt (a : Nat) (p : Program) (count : BitVec 16) : State a :=
  (fresh a).start p (start count 0)

def ahead (a : Nat) (p : Program) (count : BitVec 16) : List (BitVec 2) → State a
  | [] => tick p (beginAt a p count) 0
  | x :: h => tick p (ahead a p count h) x

variable (p s x y z) (count : BitVec 16)

theorem early :
    fill (engine p (fill s y z)) 0 0 = fill (engine p (fill s 0 z)) 0 0 := by
  have go : (fill s y z).canReserve = (fill s 0 z).canReserve := rfl
  have ready : (fill s y z).waitReady = (fill s 0 z).waitReady := rfl
  cases ph : s.phase <;> simp only [engine,go,ready]
  all_goals simp only [fill,ph]
  all_goals (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

def latch (s : State a) (x y : BitVec 2) (e : State a) : State a :=
  {e with tx := s.tx.tick none s.enginePop, rx := s.rx.tick s.enginePush false,
          txAccepted := s.txAccepted, rxPopped := s.rxPopped,
          samplerFirst := x, samplerSecond := y}

theorem idle_eq :
    step p (idle x) s = latch s x s.samplerFirst (fill (engine p s) 0 0) := by
  change clock p (idle x) s = _
  simp [clock,latch,fill,idle,State.hostPush,State.hostPop,
    Program.Streaming.Queue.willPush,Program.Streaming.Queue.willPop]

theorem move :
    step p (idle x) (fill s y z) = fill (tick p s z) x y := by
  rw [idle_eq,early]
  change _ = fill (step p (idle 0) (fill s 0 z)) x y
  rw [idle_eq]
  rfl

theorem first :
    actual a p count [x] = fill (beginAt a p count) x 0 := by
  rfl

theorem shift :
    actual a p count (x::y::h) = fill (ahead a p count h) x y := by
  induction h generalizing x y
  · rw [actual,first]
    exact move p _ x y 0
  rename_i z h ih
  rw [actual,ih]
  exact move p _ x y z

end Pinwheel.Collective.Seven.Machine
