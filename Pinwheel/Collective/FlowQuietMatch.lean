import Pinwheel.Collective.FlowQuietFeedback

/-! Under the predicted inputs, every role produces the
predicted outputs. The reader also stores the answer. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

variable (d : Setup) (l : Board) {t : Nat}

variable {a n : Nat} {p : Program} {h : Execution a p}

def fed (i : Role) (e : Execution a p) :=
  ∀ t, (e.input t).rawInputs = pinsIn l (expected d l) i t

def emitsAt (i : Role) (e : Execution a p) :=
  Sends e (output d l i).1 (output d l i).2

theorem locateAt (s : Loaded h findCode 1) (seen : fed d l .gap h) :
    emitsAt d l .gap h := by
  apply locate s
  apply Ready.of (Quiet.gap (a:=d.a) (b:=d.b) (route d l))
  intro t _ _
  rw [Gate.sees,seen,pinsIn,emptyPair,ticksAt,grants,vacancy,not_or]

theorem competeAt (i : Fin 3) (s : Loaded h (crewCode i) 1) (seen : fed d l (.crew i) h) :
    emitsAt d l (.crew i) h := by
  apply compete i.isLt s
  apply Ready.of (responder (delays l i) (column d.book i) ((route d l).found (a:=d.a) (b:=d.b)).1
    (v:=vacancyTime d l) (d:=(route d l).clock) rfl)
  intro t _ _
  rw [Gate.sees,seen,pinsIn,callPair,jobAt,vetoAt,contact]

theorem readAt (s : Loaded h readCode 1) (seen : fed d l .rx h) :
    emitsAt d l .rx h ∧ Recorded h (receiveTime d l) (answer d l) := by
  have first := (Quiet.read (a:=d.a) (b:=d.b) (delays l) d.book (route d l)).1
  have test : Ready h reader 302 (receiveTime d l) := by
    apply Ready.of first
    intro t _ _
    rw [Gate.sees,seen,pinsIn,takePair,raceAt]
    rfl
  obtain ⟨pins,record⟩ := capture s test
  have value : (h.input (receiveTime d l)).rawInputs[1] = answer d l := by
    apply Bool.eq_iff_iff.mpr
    rw [seen,pinsIn,valuePair,questionAt d l test.starts]
    exact sample (delays l) d.book (route d l) d.a d.b (l.usual (.table,0) .rx) d.mask
  rw [value] at record
  exact ⟨pins,record⟩

theorem role (i : Role) (s : Loaded h (source d i) (count d i)) (seen : fed d l i h) :
    emitsAt d l i h := by
  cases i
  case jobA j =>
    apply job (route:=(route d l).left) (x:=d.a.testBit) j.isLt tapA s
    intro t _ _
    rw [Gate.sees,seen,pinsIn,freePair,blockA]
  case jobB j =>
    apply job (route:=(route d l).right) (x:=d.b.testBit) j.isLt tapB s
    intro t _ _
    rw [Gate.sees,seen,pinsIn,freePair,blockB]
  case clock => exact clock s
  case gap => exact locateAt d l s seen
  case column i => exact roster s
  case crew i => exact competeAt d l i s seen
  case table => exact showTable (question d.mask) rfl s
  case rx => exact (readAt d l s seen).1

end Machine

end Pinwheel.Collective.Flow.Quiet
