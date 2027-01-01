import Pinwheel.Collective.FlowTrioStart
import Pinwheel.Collective.FlowRowProof

/-! Instantiate the reusable edit library with the three words.
Pay at most 17 slots per exchange with the empty roster. -/
namespace Pinwheel.Collective.Flow.Trio

open Screen Cmd

variable {ι : Type} {g : List ι} {x y d : Mask ι} {w : List (Cmd ι)}

def book (ι : Type) : Row.Library ι (Cmd ι) :=
  ⟨fun d => proper.map (rename d),fun d => full.map (rename d),
    fun d => put.map (rename d),A⟩

def lower (u : Cmd ι) := (op u).emit

variable [DecidableEq ι] [DecidableEq (Mask ι)]

def code (g : List ι) := (book ι).code g

omit [DecidableEq ι] [DecidableEq (Mask ι)] in
theorem same : tape w = w.map lower := by
  rw [tape,List.map_map]
  rfl

theorem correct (c : Covers g) : Row.Correct (book ι) g lower := by
  constructor
  · intro u
    rw [←same]
    exact valid
  · intro t h y
    simpa only [Row.run,book,run,same] using exchange (x:=y) c h
  · intro t h y
    simpa only [Row.run,book,run,same] using change_full (x:=y) c h
  · intro t h y
    simpa only [Row.run,book,run,same,first] using collapse (x:=y) c h
  · intro i h y
    simpa only [Row.run,book,run,same] using one (x:=y) c h
  intro y
  simpa only [Row.run,book,run,same,first] using merge_full (x:=y) c

omit [DecidableEq ι] [DecidableEq (Mask ι)] in
theorem time : Row.Bounded (book ι) 17 := by
  constructor <;> simp [book,proper,full,put,stem]

theorem execute (c : Covers g) (e : InPlace.Edit (Mask ι)) :
    run g (enroll x) (code g e) = enroll (InPlace.edit x e) := by
  rw [run,same]
  exact (correct c).execute c e

theorem edit_cost (e : InPlace.Edit (Mask ι)) : (tape (code g e)).length ≤ 51 := by
  rw [cost]
  exact time.edit e

end Pinwheel.Collective.Flow.Trio
