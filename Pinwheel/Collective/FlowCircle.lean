import Pinwheel.Collective.FlowMemory

/-! Which questions can the future ask of a local state?
The yes set has to be an interval on a circle, including the empty
and full intervals. This limits the influence of a single pulse. -/
namespace Pinwheel.Collective.Flow.Circle

open Duplex

def Arc (f : Phase → Bool) : Prop :=
  f .b6 = f .b7 ∧ (f .live = f .a5 → f .a4 = f .b6 → f .live = f .a4)

def backwards (f : Phase → Bool) (x : Contact) (s : Phase) :=
  f (update s x.answer x.keep x.listen)

def observe (w : List Contact) (s : Phase) := off (follow s w)

variable {f : Phase → Bool} {x y : Contact}

theorem Arc.pull (h : Arc f) (x : Contact) : Arc (backwards f x) := by
  unfold Arc backwards at *
  grind [update]

theorem arc_observe (w : List Contact) : Arc (observe w) := by
  induction w
  · exact ⟨rfl,fun h => by contradiction⟩
  rename_i x w ih
  exact ih.pull x

/-- At least one entire side has the same wave. Marker edits are allowed. -/
def OneSide (x y : Contact) : Prop :=
  x.listen = y.listen ∧
  (x.answer.left = y.answer.left ∧ x.keep.left = y.keep.left ∨
   x.answer.right = y.answer.right ∧ x.keep.right = y.keep.right)

def rises (p q : Phase → Bool) : Prop :=
  ∀ s, p s = true → q s = true

theorem Arc.unate (h : Arc f) (e : OneSide x y) :
    rises (backwards f x) (backwards f y) ∨ rises (backwards f y) (backwards f x) := by
  unfold Arc OneSide rises backwards at *
  grind [update, cases Phase]

theorem one_side (u v : List Contact) (e : OneSide x y) :
    rises (observe (u ++ x::v)) (observe (u ++ y::v)) ∨
    rises (observe (u ++ y::v)) (observe (u ++ x::v)) := by
  induction u
  · exact (arc_observe v).unate e
  rename_i a u ih
  exact ih.imp (fun h s => h (update s a.answer a.keep a.listen))
    (fun h s => h (update s a.answer a.keep a.listen))

theorem no_toggle (u v : List Contact) (e : OneSide x y) (s t : Phase)
    (a : observe (u ++ x::v) s ≠ observe (u ++ y::v) s)
    (b : observe (u ++ x::v) t ≠ observe (u ++ y::v) t) :
    observe (u ++ x::v) s = observe (u ++ x::v) t := by
  have h := one_side u v e
  rcases h with h|h <;> have p := h s <;> have q := h t <;>
    cases hs : observe (u ++ x::v) s <;> cases ht : observe (u ++ x::v) t <;> grind

end Pinwheel.Collective.Flow.Circle
