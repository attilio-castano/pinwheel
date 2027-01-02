import Pinwheel.Collective.FlowOverlap
import Pinwheel.Collective.FlowPhysical
import Pinwheel.Collective.AdmitJob
import Pinwheel.Collective.OpportunityProgram

/-! Two callers inherit the same boundary. A greedy conflict graph also has
an overlapping realization. Dispatch uses both times to keep its listeners. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {u : Action ι} {p : States ι}
  {w v : List (Action ι)}

variable {jobs : List Nat} {n : Nat} {e : Admit.Graph} {r : Admit.Request}
  {h a : ι → Bool} {vs : List (Opportunity.Round ι)}

theorem admissions (z : 0 ∈ jobs) : Covered jobs Inhibit.initial (Admit.slots e r n) := by
  apply anchored z rfl
  intro u m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  simp [Admit.job,Admit.conflict]

theorem decisions (z : 0 ∈ jobs) (h : Admit.allJobs jobs n) :
    (run jobs (liftPool Inhibit.initial) ((Admit.slots e r n).map ballot)).words.map Pair.left =
      Admit.decisions e r n := by
  have a := match_overlap (admissions (e:=e) (r:=r) (n:=n) z)
  simp only [common,compressed,Prod.mk.injEq] at a
  exact a.2.1.trans (Admit.answers e r h)

theorem dispatch : Valid (Opportunity.tape h a vs) := by
  rw [Opportunity.tape,valid_cons]
  refine ⟨.inl rfl,?_⟩
  intro u m
  obtain ⟨v,_,b⟩ := List.mem_flatMap.mp m
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp b
  cases p <;> exact .inl rfl

theorem reported : run g (forget initial) (Opportunity.tape h a vs) =
    report (play g initial (Opportunity.tape h a vs)) := by
  exact refine dispatch

end Pinwheel.Collective.Flow
