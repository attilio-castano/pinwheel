import Pinwheel.Collective.FlowReturnProblem
import Pinwheel.Collective.FlowReturnParallel

/-! Source masks and table data, compiled without intermediate addresses. -/
namespace Pinwheel.Collective.Flow.Return

namespace Edit
open Duplex Line

def jobs (a b : Nat) := Parallel.load 6 a.testBit b.testBit :: Six.jobs.map retire
variable {a b : Nat}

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
