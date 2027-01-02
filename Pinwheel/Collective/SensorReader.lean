import Pinwheel.Collective.SensorTap

/-! One program per listening strategy. The input word never depends
on the sender program, the data or the two delays. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

inductive Reader | three | four | early | full | wait deriving DecidableEq, Repr

def listen : Instruction := .driveWait {} (high .unbounded)

def pause (n : Fin 256) : Row := {low := n}

def Reader.pick : Reader → Row
  | .four => {low := 1, high := 1, receive := true}
  | .early => {low := 0, high := 8, receive := true}
  | _ => {low := 1, high := 6, receive := true}

def Reader.source (r : Reader) : List Instruction :=
  match r with
  | .full => [listen, r.pick.op, .halt]
  | .wait => [listen, (pause 232).op, listen, r.pick.op, .halt]
  | _ => [listen, (pause 236).op, r.pick.op, .halt]

def Reader.count : Reader → Nat
  | .full => 27
  | .four => 4
  | _ => 3

def Reader.offset (r : Reader) (e : Nat) :=
  match r with
  | .full => 0
  | .wait => 240 + e
  | _ => 240

def Reader.streamPC : Reader → BitVec 7
  | .full => 1
  | .wait => 3
  | _ => 2

def Reader.origin (r : Reader) (t e : Nat) := t+r.offset e

def Reader.stop (r : Reader) (t e : Nat) :=
  r.origin t e + 4 + r.pick.period*r.count + 1

theorem Reader.legal (r : Reader) : Supported r.source := by
  cases r <;> decide +kernel

def Reader.image (r : Reader) : Compiled r.source {} :=
  ⟨r.source.map encode, r.legal, rfl⟩

abbrev Reader.chip (r : Reader) := r.image.program

def Reader.ask (r : Reader) := times (r.pick.low.val+3) r.pick.period r.count

def Reader.word (r : Reader) (x : Label) (e : Nat) :=
  match r with
  | .full => List.replicate 24 true ++ (Sensor.three 4 10).map (delayed x e)
  | .wait => (Sensor.three 4 10).map (level x)
  | .early => (Sensor.three 3 11).map (delayed x e)
  | .three => (Sensor.three 4 10).map (delayed x e)
  | .four => (Sensor.four 4 5).map (delayed x e)

variable {r : Reader} {t e : Nat} {x : Label}

theorem Reader.reads (r : Reader) :
    r.chip.fetch r.streamPC.toNat = some r.pick.op ∧ r.pick.receive = true ∧
    r.chip.fetch (r.streamPC+1).toNat = some .halt := by
  cases r <;> exact ⟨rfl,rfl,rfl⟩

theorem Reader.passive (r : Reader) : r.pick.base = {} ∧ r.pick.top = {} := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem Reader.size (r : Reader) : 0 < r.count ∧ r.count ≤ 32 := by
  cases r <;> decide

theorem Row.pitch (r : Row) (s n : Nat) :
    ¬Tolerates (times s r.period n) 2 := by
  intro ok
  have now := (Sensor.clock.mp ok).1
  unfold Row.period at now
  omega

end Pinwheel.Collective.Sensor
