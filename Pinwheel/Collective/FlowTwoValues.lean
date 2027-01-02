import Pinwheel.Collective.FlowCuts

/-! Any interval predicate may steer a choice of any two local states.
The phases in the result are compared under all continuations. -/
namespace Pinwheel.Collective.Flow.Circle

open Duplex

variable {f : Phase → Bool} {a b s t : Phase} {w v : List Contact}

theorem follow_append (s : Phase) (w v : List Contact) :
    follow s (w ++ v) = follow (follow s w) v := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih => exact ih (update s x.answer x.keep x.listen)

private def clearAll : Contact := ⟨empty,empty,empty⟩
private def takeA : Contact := ⟨⟨true,false⟩,empty,⟨true,false⟩⟩
private def takeB : Contact := ⟨⟨false,true⟩,empty,⟨false,true⟩⟩
private def together : Contact := ⟨⟨true,false⟩,⟨false,true⟩,⟨true,false⟩⟩
private def renew : Contact := ⟨empty,full,empty⟩

/-- A permission becomes an early hold. Every hold becomes a permission. -/
def invert : List Contact := [renew,cross,takeA]

private def target : Phase → Phase → List Contact
  | .live, .live => [clearAll]
  | .live, .a4 => []
  | .live, .a5 => [release]
  | .live, _ => [release,cross]
  | .a4, .live => invert
  | .a4, .a4 => [clearAll,takeA]
  | .a4, .a5 => [release,takeA]
  | .a4, _ => [release,cross,together]
  | .a5, .live => invert ++ [release]
  | .a5, .a4 => invert ++ [release,takeA]
  | .a5, .a5 => [clearAll,takeA,release]
  | .a5, _ => [release,cross,together,renew]
  | _, .live => invert ++ [release,cross]
  | _, .a4 => invert ++ [release,cross,together]
  | _, .a5 => invert ++ [release,cross,together,renew]
  | _, _ => [clearAll,takeB]

theorem inverted_phase (s : Phase) : follow s invert = if off s then .live else .a4 := by
  cases s <;> rfl

private theorem target_ok (a b : Phase) (c : Bool) :
    reduce (follow (if c then .live else .a4) (target b a)) = reduce (if c then b else a) := by
  cases a <;> cases b <;> cases c <;> rfl

def steer (f : Phase → Bool) (a b : Phase) :=
  ask f ++ (invert ++ target b a)

def Routes (w : List Contact) (f : Phase → Bool) (a b : Phase) :=
  ∀ s, reduce (follow s w) = reduce (if f s then b else a)

theorem Arc.steer (h : Arc f) (a b : Phase) : Routes (Circle.steer f a b) f a b := by
  intro s
  rw [Circle.steer,follow_append,follow_append,inverted_phase]
  have e : off (follow s (Circle.ask f)) = f s := congrFun h.ask.1 s
  rw [e]
  exact target_ok a b (f s)

theorem Arc.steer_length (h : Arc f) (a b : Phase) : (Circle.steer f a b).length ≤ 13 := by
  have t : (target b a).length ≤ 7 := by cases a <;> cases b <;> decide +kernel
  simp only [Circle.steer,List.length_append,show invert.length = 3 from rfl]
  have := h.ask.2
  omega

theorem Routes.question (r : Routes w f a b) (v : List Contact) (s : Phase) :
    observe (w ++ v) s = if f s then observe v b else observe v a := by
  rw [observe,follow_append,(four _ _).mpr (r s) v]
  cases f s <;> rfl

theorem Routes.arc (r : Routes w f a b) (h : reduce a ≠ reduce b) : Arc f := by
  have d : ∃ v, observe v a ≠ observe v b := by
    exact Classical.byContradiction fun p => h ((four a b).mp (fun v =>
      Classical.byContradiction (fun k => p ⟨v,k⟩)))
  obtain ⟨v,e⟩ := d
  have m := arc_observe (w ++ v)
  simp only [Arc,r.question] at m
  unfold Arc
  grind

theorem routes_iff (h : reduce a ≠ reduce b) :
    (∃ w, Routes w f a b) ↔ Arc f := by
  exact ⟨fun ⟨_,r⟩ => r.arc h,fun u => ⟨_,u.steer a b⟩⟩

end Pinwheel.Collective.Flow.Circle
