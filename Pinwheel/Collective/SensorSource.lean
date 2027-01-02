import Pinwheel.Collective.SensorTrain
import Pinwheel.Collective.SensorRegular

/-! Compile the three existing sensor programs. PD_SCK is high during
the phase called LOW. The peer advances one tick after each rising edge. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

inductive Mode | a128 | b32 | a64 deriving DecidableEq, Repr

def out (b : Bool) : Pins := ⟨if b then 1 else 0, 1⟩

def data : Row := ⟨4, 3, out true, out false, true⟩
def select : Row := ⟨5, 3, out true, out false, false⟩
def ready : Instruction := .driveWait (out false) low
def finish : Instruction := .driveWait (out true) (high (.misses 11))

def Mode.source : Mode → List Instruction
  | .a128 => [ready, data.op, finish, .halt]
  | .b32 => [ready, data.op, select.op, finish, .halt]
  | .a64 => [ready, data.op, select.op, select.op, finish, .halt]

theorem Mode.legal (m : Mode) : Supported m.source := by
  cases m <;> decide +kernel

def Mode.image (m : Mode) : Compiled m.source (out false) :=
  ⟨m.source.map encode, m.legal, rfl⟩

abbrev Mode.chip (m : Mode) := m.image.program

def bits (v : BitVec 24) := (List.range 24).map v.getMsbD

def lastBit (v : BitVec 24) := v.getMsbD 23

def Mode.label (m : Mode) (v : BitVec 24) : Label :=
  match m with
  | .a128 => if lastBit v then .odd else .even
  | .b32 => .b32
  | .a64 => .a64

def width : Label → Nat
  | .odd => 3
  | .even => 5
  | .b32 => 15
  | .a64 => 27

/-- Candidate traces relative to DOUT-ready at d. -/
def dout (v : BitVec 24) (d t : Nat) :=
  if t < d then true
  else if t < d+5 then false
  else if t < d+245 then v.getMsbD ((t-(d+5))/10)
  else true

def sck (x : Label) (d t : Nat) :=
  if t < d+4 then false
  else if t < d+244 then decide ((t-(d+4))%10 < 6)
  else level x (t-(d+244))

variable {d t i : Nat} {v : BitVec 24} {x : Label}

theorem lastBit_eq (v : BitVec 24) : lastBit v = v[0] := by
  rfl

theorem dataPoint (h : i < 24) :
    dout v d (d+4+10*i+3) = v.getMsbD i := by
  have div : (d+4+10*i+3-(d+5))/10 = i := by omega
  simp only [dout, ↓reduceIte,show ¬ d+4+10*i+3 < d by omega,show ¬ d+4+10*i+3 < d+5 by omega,
    show d+4+10*i+3 < d+245 by omega,div]

theorem last (lo : d+243 ≤ t) (hi : t < d+245) : dout v d t = lastBit v := by
  simp [dout,lastBit,show ¬ t < d by omega,show ¬ t < d+5 by omega,hi,
    show (t-(d+5))/10 = 23 by omega]

theorem released (lo : d+245 ≤ t) : dout v d t = true := by
  simp [dout, show ¬ t < d by omega,show ¬ t < d+5 by omega,Nat.not_lt.mpr lo]

theorem firstSelection (x : Label) (d : Nat) :
    sck x d (d+243) = false ∧ sck x d (d+244) = true := by
  cases x <;> simp [sck,level]

end Pinwheel.Collective.Sensor
