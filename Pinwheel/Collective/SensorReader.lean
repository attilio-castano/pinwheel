import Pinwheel.Collective.SensorPlan

/-! Compile one set of parameters into WAIT, optional timing
instructions, a passive row, and HALT. Preserve the original five
names as a finite library of plans. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

def listen : Instruction := .driveWait {} (high .unbounded)

def pause (n : Fin 256) : Row := {low := n}

def Plan.source (r : Plan) : List Instruction :=
  match r.ref with
  | .data => [listen, r.pick.op, .halt]
  | .edge => [listen, (pause 232).op, listen, r.pick.op, .halt]
  | .timer => [listen, (pause 236).op, r.pick.op, .halt]

def Plan.streamPC (r : Plan) : BitVec 7 :=
  match r.ref with
  | .data => 1
  | .edge => 3
  | .timer => 2

theorem Plan.legal (r : Plan) : Supported r.source := by
  rcases r with ⟨ref,s,p,n,h⟩
  cases ref <;> simp [source,Supported,supportedFrom,Plan.pick,Row.op,listen,pause,
    Instruction.Canonical,Instruction.isStream,List.countP_cons] <;> decide

def Plan.image (r : Plan) : Compiled r.source {} :=
  ⟨r.source.map encode, r.legal, rfl⟩

abbrev Plan.chip (r : Plan) := r.image.program

theorem Plan.row {r : Plan} {i : Instruction} {k : Nat} (h : r.source[k]? = some i) :
    r.chip.fetch k = some i := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  exact (r.image.program_fetch _ lt).trans h

theorem Plan.reads (r : Plan) :
    r.chip.fetch r.streamPC.toNat = some r.pick.op ∧ r.pick.receive = true ∧
    r.chip.fetch (r.streamPC+1).toNat = some .halt := by
  refine ⟨row ?_,rfl,row ?_⟩
  all_goals cases h : r.ref <;> rw [source,streamPC,h] <;> rfl

theorem Plan.waits (r : Plan) : r.chip.fetch 0 = some listen := by
  apply row
  cases h : r.ref <;> rw [source,h] <;> rfl

def Plan.three : Plan := ⟨.timer,4,10,3,by decide⟩
def Plan.four : Plan := ⟨.timer,4,5,4,by decide⟩
def Plan.early : Plan := ⟨.timer,3,11,3,by decide⟩
def Plan.full : Plan := ⟨.data,4,10,3,by decide⟩
def Plan.wait : Plan := ⟨.edge,4,10,3,by decide⟩

inductive Reader | three | four | early | full | wait deriving DecidableEq, Repr

def Reader.plan : Reader → Plan
  | .three => .three
  | .four => .four
  | .early => .early
  | .full => .full
  | .wait => .wait

instance : Coe Reader Plan := ⟨Reader.plan⟩

abbrev Reader.word (r : Reader) := r.plan.word

theorem Row.pitch (r : Row) (s n : Nat) :
    ¬Tolerates (times s r.period n) 2 := by
  intro ok
  have now := (Sensor.clock.mp ok).1
  unfold Row.period at now
  omega

end Pinwheel.Collective.Sensor
