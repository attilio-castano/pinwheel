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

def shift (i : Port) : Row :=
  { low := .ofNat 256 (7*2^i.val-2), high := .ofNat 256 (7*2^i.val-1) }

def say (d : Nat) : Row :=
  { low := .ofNat 256 (d-2), high := 3, top := 1, stream := false }

def store (f : Table) (j : Nat) : Row :=
  { low := 12, high := 12, stream := false,
    base := if f (owner (2*j)) then 0 else 1,
    top := if f (owner (2*j+1)) then 0 else 1 }

def pages (f : Table) := (List.range 32).map fun j => (store f j).op

def gap (w : Nat) := (block 0 w).op

def take : Sensor.Row := {low := 1, receive := true}

def source (f : Table) (i : Port) : List Instruction :=
  match i.val with
  | 0 => [(shift 0).op,(say 163).op,.halt]
  | 1 => [gap 166,waitLow,(shift 1).op,(say 19).op,.halt]
  | 2 => [gap 190,waitLow,(shift 2).op,(say 51).op,.halt]
  | 3 => [gap 246,waitLow,(shift 3).op,(say 107).op,.halt]
  | 4 => [gap 416,(shift 4).op,(say 163).op,.halt]
  | 5 => [gap 358,waitLow,(shift 5).op,gap 451] ++ pages f ++ [.halt]
  | _ => [gap 291,gap 291,waitLow,gap 448,gap 448,take.op,.halt]

def count (x : Address) (i : Port) := if i = 6 then 1 else digit x i.val

def depth (i : Port) : Nat := match i.val with
  | 0 => 3
  | 4 => 4
  | 5 => 37
  | 6 => 7
  | _ => 5

variable (f : Table) (i : Port)

theorem tableLegal : Supported (source f 5) := by
  refine ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,rfl,?_⟩
  change ∀ row ∈ [gap 358,waitLow,(shift 5).op,gap 451] ++ pages f ++ [.halt], row.Canonical
  intro row present
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,pages,List.mem_map] at present
  rcases present with ((rfl|rfl|rfl|rfl)|⟨k,_,rfl⟩)|rfl
  all_goals first | decide | simp [store,Row.op,Row.cell,Instruction.Canonical,Program.Streaming.Cell.PulseCanonical]

theorem cases7 : ∀ k : Port, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  decide +kernel

theorem legal : Supported (source f i) ∧ (source f i).length = depth i := by
  rcases cases7 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨tableLegal f,rfl⟩ | exact ⟨of_decide_eq_true rfl,rfl⟩

theorem sizes : ∀ x i, count x i ≤ 1 := by
  decide +kernel

def image : Compiled (source f i) {} :=
  ⟨(source f i).map Program.StreamingReady.encode,(legal f i).1,rfl⟩

abbrev chip := (image f i).program

theorem row {k : Nat} {op : Instruction} (ok : (source f i)[k]? = some op) :
    (chip f i).fetch k = some op := by
  have lt := (List.getElem?_eq_some_iff.mp ok).choose
  exact ((image f i).program_fetch _ lt).trans ok

theorem amount :
    ((List.finRange 7).map fun k => (image f k).words.length).sum = 66 ∧
    ∀ k, (image f k).words.length ≤ 37 := by
  have size (j : Port) : (image f j).words.length = depth j := by
    simpa [image] using (legal f j).2
  simp only [size]
  decide +kernel

theorem fixed (g : Table) (other : i ≠ 5) : source f i = source g i := by
  rcases cases7 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | contradiction

end Pinwheel.Collective.SingleBus
