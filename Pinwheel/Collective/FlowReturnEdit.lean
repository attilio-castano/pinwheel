import Pinwheel.Collective.FlowReturnSearch

/-! Source masks and table data, compiled without intermediate addresses. -/
namespace Pinwheel.Collective.Flow.Return

namespace Edit
open Duplex Line

def left (i j : Nat) := (j == 2 && i == 4) || (j == 4 && i == 5)
def right (i j : Nat) := i == j+1

def jobs (a b : Nat) := Parallel.load 6 a.testBit b.testBit :: Six.jobs.map retire
def vacant (a b : Nat) := Parallel.vacant 6 left right a.testBit b.testBit
def firstJob (a b : Nat) := Search.job 6 left right a.testBit b.testBit

def rows := [3,0,6,7,4,2,0]

def assigned (a b : Nat) (table : List Nat) :=
  Search.bookAt table (firstJob a b)

def answer (a b : Nat) (table : List Nat) (mask : Nat) :=
  mask.testBit (assigned a b table)

/-- Precompute one bit per possible job without seeing either provider. -/
def direct (table : List Nat) (mask : Nat) :=
  table.map (fun row => mask.testBit (Search.crew row))

variable {a b mask i j : Nat} {table : List Nat}

theorem agrees (j : Nat) : Parallel.turn 6 left right j = Six.job j := by
  have h : (Parallel.turn 6 left right j).drop = (Six.job j).drop := by
    funext i
    simp only [Parallel.turn,Six.job,Admit.conflict,left,right,Pair.mk.injEq]
    constructor <;> apply Bool.eq_iff_iff.mpr <;> simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] <;> omega
  exact congrArg (fun d => Action.mk (Six.job j).offer d full) h

theorem available :
    idle Six.owners (Parallel.load 6 a.testBit b.testBit) Six.jobs = vacant a b := by
  have h : Six.jobs = Parallel.jobs 6 left right 6 := by
    simp [Six.jobs,Parallel.jobs,funext agrees]
  rw [h]
  exact Parallel.joint (n:=6) (e:=left) (f:=right) (x:=a.testBit) (y:=b.testBit)

theorem found : firstJob a b ≤ 6 ∧ Least (vacant a b) (firstJob a b) := by
  exact Search.vacancy

theorem precompute (bound : firstJob a b < table.length) :
    (direct table mask)[firstJob a b]? = some (answer a b table mask) := by
  simp [direct,List.getElem?_map,List.getElem?_eq_getElem bound,answer,assigned,Search.bookAt]

theorem forwards (seven : table.length = 7) :
    assigned a b table < 4 ∧ Least (ask (vacant a b) Six.crews (table.map Six.names))
      (assigned a b table) := by
  apply Search.selected _ found.2
  rw [seven]
  exact Nat.lt_succ_of_le found.1

def outcome (a b mask : Nat) (table := rows) :=
  (firstJob a b, assigned a b table, answer a b table mask)

example : outcome 0b110001 0b111110 0b0010 = (2,1,true) := by
  decide +kernel

example : outcome 0b110101 0b111110 0b0010 = (4,2,false) := by
  decide +kernel

example : outcome 63 63 8 = (6,3,true) := by
  decide +kernel

open Program.StreamingReady Pipeline

variable {d : Nat} {source : Inhibit.Board d Nat} {port : Program} {h : Execution d port}
  {delay : Nat → Nat}

/-- The common interface offered to either continuation. -/
theorem vacancy (fixed : Signal.Exit source Six.owners Six.owners 350 (jobs a b) 8)
    (data : ∀ i ∈ Six.owners, delay i ≤ 8) (first : Adapter false h 511)
    (pins : Link h Six.owners (Signal.track source) delay (fun _ => 0) 513 73)
    (quiet : ∀ i ≥ 513, (h.input i).command ≠ 3) :
    Offers (overlay h 511 1) 7 (vacant a b) := by
  obtain ⟨keep,once,each⟩ := Six.owned
  rw [← available]
  exact fromJobs (n:=Six.jobs.length) (bridge (u:=Parallel.load 6 a.testBit b.testBit) (δ:=1)
    rfl keep once each fixed data first (fun _ => Nat.le_refl 0) (by decide) (by decide +kernel) pins quiet)

end Edit

end Pinwheel.Collective.Flow.Return
