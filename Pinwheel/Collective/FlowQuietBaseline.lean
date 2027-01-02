import Pinwheel.Collective.FlowQuietTrace

/-! The original Flow source is a special case. No timing choices
or exact in-range delays have to be supplied to the source evaluator. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

variable (d : Desk) (l : Lags)

def panel := route (standard d) (ordinary l)

theorem defaultA : (panel d l).left.edge = Edit.left := by
  funext j i
  apply Bool.eq_iff_iff.mpr
  simp [panel,route,Route.left,standard,Route.edge,Route.reads,Route.date,Dial.atSlot,
    ordinary,Arrival.live,Edit.left]
  omega

theorem defaultB : (panel d l).right.edge = Edit.right := by
  funext j i
  apply Bool.eq_iff_iff.mpr
  simp [panel,route,Route.right,standard,Route.edge,Route.reads,Route.date,Dial.atSlot,
    ordinary,Arrival.live,Edit.right]
  omega

theorem defaultRequests (x : Admit.Request) :
    (panel d l).left.allow x = x ∧ (panel d l).right.allow x = x := by
  constructor <;> funext j <;> simp [Route.allow,panel,route,Route.left,Route.right,standard]

theorem defaultVacancy : (panel d l).vacant d.a d.b = Edit.vacant d.a d.b := by
  unfold Join.vacant
  rw [defaultA,defaultB,(defaultRequests d l _).1,(defaultRequests d l _).2]
  rfl

theorem defaultAnswer : (selected d l,winner d l,answer d l) =
    Edit.outcome d.a d.b d.mask d.book := by
  have eq : (panel d l).firstJob d.a d.b = Edit.firstJob d.a d.b := by
    unfold Join.firstJob
    rw [defaultA,defaultB,(defaultRequests d l _).1,(defaultRequests d l _).2]
    rfl
  unfold panel at eq
  unfold selected winner answer Join.answer Join.assigned
  erw [eq]
  rfl

end Machine

end Pinwheel.Collective.Flow.Quiet
