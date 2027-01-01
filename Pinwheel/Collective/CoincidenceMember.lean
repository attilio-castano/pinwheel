import Pinwheel.Collective.CoincidenceCompile

/-! Only actual listening ports need programs representing their requested predicates. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot Port atSlot wiring groups question reader)
open Duplex (Offer full)
variable {j k n : Nat} {bs cs : List Banks} {g : List Port} {i : Port}
open Rectangle (Side firstCode secondCode leftTest rightTest oddAt issue job prefixCost)
open Program.StreamingReady Pipeline
variable {x y : Label} {lhs rhs : List (Label → Bool)} {d : Nat}
  {u w : Port → List Checkpoint.Test} {start : Nat}
  {depth height : Nat} {b0 : Inhibit.Board depth Port} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout}
open Rectangle (Spans monitor accepted)
variable {fs : List (Label → Bool)} {f : Label → Bool} {b : Bool} {z : Port → Label → Bool}

open Rectangle (listeners subset)
variable {ls : List (List Box)} {l : List Box}

theorem recorded (e : i ∈ listeners j ls) : ∃ l ∈ ls, question i ∈ l := by
  induction ls generalizing j
  · simp [listeners] at e
  rename_i l ls ih
  rw [listeners] at e
  rcases List.mem_append.mp e with a|a
  · refine ⟨l,List.mem_cons_self,?_⟩
    rw [←Rectangle.eachBox (j:=j) (l:=l)]
    exact List.mem_map_of_mem a
  obtain ⟨r,m,h⟩ := ih a
  exact ⟨r,List.mem_cons_of_mem _ m,h⟩

theorem covered (h : Enough n fs bs) (e : Standings.Member (wiring (interleave bs)) reader i) :
    Filters n fs (question i) := by
  obtain ⟨u,v⟩ := e
  simp only [wiring,List.mem_cons] at u
  rcases u with rfl|rfl|rfl|u <;> try contradiction
  obtain ⟨r,a,t⟩ := recorded u
  exact h _ a _ t

end Pinwheel.Collective.Coincidence
