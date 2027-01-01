import Pinwheel.Collective.CoincidenceWiring

/-! Install each bank occurrence separately, without a collision between early and late drivers. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot Port atSlot wiring groups question reader)
open Duplex (Offer full)
variable {j k n : Nat} {bs cs : List Banks} {g : List Port} {i : Port}

theorem groupStep : groups j (2*(n+1)) =
    atSlot j :: atSlot (j+1) :: groups (j+2) (2*n) := by
  rw [groups,Nat.mul_succ,List.range'_succ,List.range'_succ,List.map_cons,List.map_cons]
  rfl

theorem stepCode : interleave (panel g question (code j n)) =
    Rectangle.panel g question (groups j (2*n)) := by
  induction n generalizing j
  · rfl
  rename_i n ih
  simp only [panel,Rectangle.panel] at ih ⊢
  rw [code,List.map_cons,interleave,groupStep,List.map_cons,List.map_cons,ih]
  simp only [collect,assigned,distinct.1,distinct.2]

theorem installed : panel (wiring (interleave bs)) question (code 0 bs.length) = bs := by
  apply unique
  rw [stepCode,←slots,Rectangle.installed]

theorem dedicated : Dedicated g reader (code j n) := by
  induction n generalizing j
  · simp [Dedicated,code]
  rename_i n ih
  intro q h
  rw [code,List.mem_cons] at h
  rcases h with rfl|e
  · refine ⟨rfl,?_⟩
    intro i _ w
    cases i <;> simp_all [reader,query,atSlot]
  exact ih q e

end Pinwheel.Collective.Coincidence
