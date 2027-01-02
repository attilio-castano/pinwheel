import Pinwheel.Collective.SingleBusCalendar
import Pinwheel.Collective.SensorTrain
import Pinwheel.Collective.FlowQuietTrainRun

/-! Exactly one stream per chip. Only the 32 pulse rows in the table
image see f. Each pair of enable bits stores two answers. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady
open Flow.Quiet.CellRun

def test : Guard := {mask := 1, limit := .misses 254}
def waitLow : Instruction := .driveWait {} test

def shift (i : Port) (q : Pitch) : Row :=
  { low := .ofNat 256 (q.move i.val / 2 - 2),
    high := .ofNat 256 (q.move i.val - q.move i.val / 2 - 1) }

def say (d : Nat) : Row :=
  { low := .ofNat 256 (d-2), high := 3, top := 1, stream := false }

def store (f : Table) (j : Nat) (q : Pitch) : Row :=
  { low := .ofNat 256 (q.first-2), high := .ofNat 256 (q.width-q.first-2), stream := false,
    base := if f (owner (2*j)) then 0 else 1,
    top := if f (owner (2*j+1)) then 0 else 1 }

def pages (f : Table) (q : Pitch) := (List.range 32).map fun j => (store f j q).op

def gap (w : Nat) := (block 0 w).op

def take : Sensor.Row := {low := 1, receive := true}

def Pitch.before (q : Pitch) := (q.mark-90)/2
def Pitch.early (q : Pitch) := q.listen/2-2
def Pitch.late (q : Pitch) := q.listen-q.listen/2-2

def source (f : Table) (i : Port) (q : Pitch) : List Instruction :=
  match i.val with
  | 0 => [(shift 0 q).op,(say 163).op,.halt]
  | 1 => [gap 166,waitLow,(shift 1 q).op,(say 19).op,.halt]
  | 2 => [gap 190,waitLow,(shift 2 q).op,(say 51).op,.halt]
  | 3 => [gap 246,waitLow,(shift 3 q).op,(say 107).op,.halt]
  | 4 => [gap (q.mark-256),(shift 4 q).op,(say 163).op,.halt]
  | 5 => [gap 358,waitLow,(shift 5 q).op,gap (q.beginAt-453)] ++ pages f q ++ [.halt]
  | _ => [gap q.before,gap q.before,waitLow,gap q.early,gap q.late,take.op,.halt]

def count (x : Address) (i : Port) := if i = 6 then 1 else digit x i.val

def depth (i : Port) : Nat := match i.val with
  | 0 => 3
  | 4 => 4
  | 5 => 37
  | 6 => 7
  | _ => 5

variable (f : Table) (i : Port) (q : Pitch)

theorem tableLegal : Supported (source f 5 q) := by
  refine ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,rfl,?_⟩
  change ∀ row ∈ [gap 358,waitLow,(shift 5 q).op,gap (q.beginAt-453)] ++ pages f q ++ [.halt], row.Canonical
  intro row present
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,pages,List.mem_map] at present
  rcases present with ((rfl|rfl|rfl|rfl)|⟨k,_,rfl⟩)|rfl
  all_goals cases q <;> first | decide | simp [store,Row.op,Row.cell,Instruction.Canonical,Program.Streaming.Cell.PulseCanonical]

theorem cases7 : ∀ k : Port, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  decide +kernel

theorem legal : Supported (source f i q) ∧ (source f i q).length = depth i := by
  rcases cases7 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case inr.inr.inr.inr.inr.inl => exact ⟨tableLegal f q,rfl⟩
  all_goals cases q <;> exact ⟨of_decide_eq_true rfl,rfl⟩

theorem sizes : ∀ x i, count x i ≤ 1 := by
  decide +kernel

def image (q : Pitch := .plain) : Compiled (source f i q) {} :=
  ⟨(source f i q).map Program.StreamingReady.encode,(legal f i q).1,rfl⟩

abbrev chip := (image f i q).program

theorem row {k : Nat} {op : Instruction} (ok : (source f i q)[k]? = some op) :
    (chip f i q).fetch k = some op := by
  have lt := (List.getElem?_eq_some_iff.mp ok).choose
  exact ((image f i q).program_fetch _ lt).trans ok

theorem amount :
    ((List.finRange 7).map fun k => (image f k q).words.length).sum = 66 ∧
    ∀ k, (image f k q).words.length ≤ 37 := by
  have size (j : Port) : (image f j q).words.length = depth j := by
    simpa [image] using (legal f j q).2
  simp only [size]
  decide +kernel

theorem fixed (g : Table) (other : i ≠ 5) : source f i q = source g i q := by
  rcases cases7 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | contradiction

end Pinwheel.Collective.SingleBus
