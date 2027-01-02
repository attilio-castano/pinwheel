import Pinwheel.Collective.FlowQuietPlate

/-! Exact role check for every mask, including all phases
before and after the sample aperture. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open Comparison (sink)
open CellRun

variable {a t u n k i f : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {g : Gate} {z : BitVec 3} {ops : List Instruction}

variable {m : Mask}

theorem showTable (v : Pattern) (same : v = question m)
    (s : Loaded h (tableCode v) v.cycles) : Sends h (driven v) never := by
  have profile := fits m
  have form := (shape m).1
  have points := timing m
  simp only [← same] at profile form points
  obtain ⟨lo,hi,len,plain,silent,active,_,_,n0,early,late,_⟩ := profile
  obtain ⟨b,d⟩ := Loaded.arm (ops:=[(table v).op,.halt]) (f:=align v) s lo hi
  have x := stream (r:=table v) b (s.atRow (i:=1) rfl) n0 plain silent active
  have atEnd : 91+align v+1+(table v).period*v.cycles = endAt v := by
    rw [len]
    unfold endAt start
    omega
  have cut := x.tail
  have tail := x.last
  rw [atEnd] at cut tail
  have done := CellRun.finish s.toLaunch (j:=2) (by omega : 90 ≤ endAt v)
    cut.1 (s.atRow (i:=2) rfl)
  refine ⟨?_,endAt v,by omega,done⟩
  intro t
  unfold driven
  rw [points t]
  by_cases before : t < start v
  · rw [d t (Nat.zero_le _) before]
    have a0 : start v ≤ endAt v := Nat.le_add_right _ _
    simp [Shows,sink,never] <;> omega
  rcases Nat.lt_trichotomy t (endAt v) with e|e|e
  · have y := x.point (u:=t)
      (by unfold start at before; omega) (by rwa [atEnd])
    have lev := levels m (t-start v)
    simp only [← same] at lev
    rw [show 91+align v+1 = start v by unfold start; omega,lev] at y
    rw [y]
    split <;> simp [Shows,sink,never] <;> omega
  · rw [e,tail,form]
    split <;> simp [Shows,sink,never] <;> omega
  rw [done.after t e]
  simp [Shows,never] <;> omega

theorem sample (l : Delays) (book : List Nat) (q : Join) (a b : Nat)
    (y : Lag) (m : Mask) :
    (¬driven (question m) (reply l book q a b - y.val)) ↔
      Return.Edit.answer a b book m := by
  have limit : reply l book q a b < 302+250 := (Quiet.read (a:=a) (b:=b) l book q).1.within
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,last⟩ := fits m
  have extra : ¬((question m).sinks = (question m).size ∧ reply l book q a b-y.val = endAt (question m)) := by
    rintro ⟨same,time⟩
    have v := last same
    omega
  rw [driven,or_iff_left extra]
  exact Pattern.response l book q a b y m

end Machine

end Pinwheel.Collective.Flow.Quiet
