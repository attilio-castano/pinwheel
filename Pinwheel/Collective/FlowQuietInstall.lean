import Pinwheel.Collective.FlowQuietJob
import Pinwheel.Collective.FlowQuietDuty
import Pinwheel.Collective.FlowQuietRoster

/-! The 22 installed programs. Inputs A and B determine only
the START arguments. No parameter depends on the selected job,
crew or answer. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

inductive Role where
  | jobA (j : Fin 6)
  | jobB (j : Fin 6)
  | clock | gap
  | column (i : Fin 3)
  | crew (i : Fin 3)
  | table | rx
  deriving DecidableEq, Repr

def ports : List Role :=
  List.ofFn Role.jobA ++ List.ofFn Role.jobB ++ [.clock,.gap] ++
  List.ofFn Role.column ++ List.ofFn Role.crew ++ [.table,.rx]

structure Desk where
  a : Nat
  b : Nat
  book : List Nat
  mask : Mask

structure Setup extends Desk where
  aRule : Settings := fun _ => {}
  bRule : Settings := fun _ => {}

def standard (d : Desk) : Setup := { toDesk := d }

instance : Coe Desk Setup := ⟨standard⟩

variable (d : Setup)

def source : Role → List Instruction
  | .jobA j => jobCode j (left j) (d.aRule j)
  | .jobB j => jobCode j (right j) (d.bRule j)
  | .clock => clockCode
  | .gap => findCode
  | .column i => rosterCode (column d.book i)
  | .crew i => crewCode i
  | .table => tableCode (question d.mask)
  | .rx => readCode

def count : Role → Nat
  | .jobA j => (d.a.testBit j).toNat
  | .jobB j => (d.b.testBit j).toNat
  | .clock => 7
  | .table => (question d.mask).cycles
  | _ => 1

theorem inventory : ports.length = 22 ∧ ports.Nodup ∧ ∀ i : Role, i ∈ ports := by
  refine ⟨rfl,by decide,?_⟩
  intro i
  cases i <;> simp [ports] <;> omega

theorem legalColumn (bit : Nat → Bool) : Supported (rosterCode bit) ∧
    (rosterCode bit).length = 5 := by
  refine ⟨⟨of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,rfl,?_⟩,rfl⟩
  simp [rosterCode,head,pack,Row.op,Row.cell,Instruction.Canonical,Program.Streaming.Cell.PulseCanonical]

def depth : Role → Nat
  | .jobA j => if j = 2 then 5 else 4
  | .jobB _ | .clock | .crew _ => 4
  | .gap | .column _ => 5
  | .table | .rx => 3

theorem legalJob (j : Nat) (v : Copy) (w : Dial) :
    Supported (jobCode j v w) ∧ (jobCode j v w).length = if v = .later then 5 else 4 := by
  cases v
  all_goals refine ⟨⟨of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,rfl,?_⟩,rfl⟩
  all_goals simp [jobCode,Gate.code,Gate.row,request,Row.op,Row.cell,block,delay,Copy.tail,
    Instruction.Canonical,Program.Streaming.Cell.PulseCanonical]
  all_goals decide

theorem legal (i : Role) : Supported (source d i) ∧ (source d i).length = depth i := by
  cases i
  case jobA j =>
    have eq : (if left j = .later then 5 else 4) = depth (.jobA j) := by
      revert j
      decide
    rw [← eq]
    exact legalJob _ _ _
  case jobB j =>
    have eq : (if right j = .later then 5 else 4) = depth (.jobB j) := by
      revert j
      decide
    rw [← eq]
    exact legalJob _ _ _
  case column i => exact legalColumn (column d.book i)
  case crew i => exact (by decide : ∀ i : Fin 3, Supported (crewCode i) ∧
    (crewCode i).length = 4) i
  case table => exact (by decide : ∀ m, Supported (tableCode (question m)) ∧
    (tableCode (question m)).length = 3) d.mask
  all_goals simp only [source,depth] <;> decide

def image (i : Role) : Compiled (source d i) {} :=
  ⟨(source d i).map Program.StreamingReady.encode,(legal d i).1,rfl⟩

def chip (i : Role) := (image d i).program

theorem upload : (ports.map fun i => (image d i).words.length).sum = 91 ∧
    ∀ i, (image d i).words.length ≤ 5 := by
  have bound (i : Role) : (image d i).words.length = depth i := by
    rw [(image d i).wordsEqual,List.length_map,(legal d i).2]
  simp only [bound]
  refine ⟨rfl,?_⟩
  intro i
  cases i <;> simp [depth] <;> split <;> decide

theorem counts (i : Role) : count d i ≤ 15 := by
  cases i <;> simp [count]
  case table => exact (by decide : ∀ m, (question m).cycles ≤ 15) d.mask
  all_goals exact (by decide : ∀ b : Bool, b.toNat ≤ 15) _

end Machine

end Pinwheel.Collective.Flow.Quiet
