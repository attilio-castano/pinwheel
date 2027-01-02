import Pinwheel.Collective.FlowQuietBaseline

/-! A late tap has the effect of a local edit. Move the guard
to a silent interval. The image, local cursor and raw feedback can
differ, yet every output waveform will be the same. -/
namespace Pinwheel.Collective.Flow.Quiet

open Admit Return

def Arrival.fix : Arrival → Arrival
  | .within d => .within d
  | .outside _ => .within 2

theorem Arrival.fixed (a : Arrival) : a.fix.live ∧
    min 2 a.fix.delay.val = min 2 a.delay.val := by
  cases a <;> simp [fix,live,delay] <;> omega

namespace Route

variable {e : Graph} (r : Route e) (x : Request) {i j : Nat}

def Single := ∀ j i, e j i → i = r.prev j

def cut (j : Nat) : Dial :=
  let path := r.lag (r.prev (r.date j)) j
  if path.live then r.dial j else {r.dial j with what := .ignore}

def fixed : Route e := {r with dial := r.cut, lag := fun i j => (r.lag i j).fix}

theorem sameDate : r.fixed.date j = r.date j := by
  simp only [date,Dial.atSlot,fixed,cut]
  by_cases h : (r.lag (r.prev (j - (r.dial j).back)) j).live <;> simp [h]

theorem preserved (one : r.Single) (u : Probe) (h : u ≠ .ignore) :
    (r.fixed.reads j i ∧ (r.fixed.dial j).what = u) ↔
    (r.reads j i ∧ (r.dial j).what = u) := by
  simp only [reads,sameDate]
  simp only [fixed,cut,Bool.and_eq_true,Arrival.fixed]
  by_cases hit : e (r.date j) i
  · rw [one _ _ hit]
    split <;> simp_all [Ne.symm h]
  simp [hit]

theorem sameEdge (one : r.Single) : r.fixed.edge = r.edge := by
  funext j i
  apply Bool.eq_iff_iff.mpr
  simp only [edge,Bool.and_eq_true,beq_iff_eq]
  exact r.preserved one _ (by decide)

theorem sameAllow (one : r.Single) : r.fixed.allow x = r.allow x := by
  funext j
  have eq (i : Nat) := r.preserved (i:=i) (j:=j) one .skip (by decide)
  apply Bool.eq_iff_iff.mpr
  simp only [allow,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,
    Bool.and_eq_false_imp,List.any_eq_false]
  grind

theorem sameLost : lost r.fixed j = lost r j := by
  unfold lost
  rw [sameDate]
  simp only [fixed,Arrival.fixed]

theorem samePosition (one : r.Single) : pos r.fixed x = pos r x := by
  funext j
  have eq : grants r.fixed x = grants r x := by rw [grants,grants,r.sameEdge one,r.sameAllow x one]
  by_cases yes : j ∈ grants r x <;> simp [pos,wait,eq,yes,sameLost]

end Route

end Pinwheel.Collective.Flow.Quiet
