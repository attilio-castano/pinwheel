import Pinwheel.Collective.FlowShapes

/-! All transformations possible when only future availability matters.
The normalization does not preserve charges or the public program. -/
namespace Pinwheel.Collective.Flow.Circle

open Duplex

variable {f : Phase → Bool} {a b s t : Phase} {w v : List Contact}

def Normal (u : Phase → Phase) :=
  (∃ w ∈ wide, u = effect w) ∨
  (∃ f a b, Arc f ∧ ∀ s, u s = reduce (if f s then b else a))

theorem flat (w : List Contact) (s : Phase) : reduce (effect w s) = effect w s := by
  unfold effect
  cases follow s w <;> rfl

theorem small.routes (h : small w) : ∃ f a b, Arc f ∧ Routes w f a b := by
  rcases h with ⟨a,b,k⟩
  by_cases e : ∀ s, effect w s = effect w .live
  · exact ⟨fun _ => false,effect w .live,effect w .live,⟨rfl,by simp⟩,
      fun s => (e s).trans (flat w .live).symm⟩
  obtain ⟨y,hy⟩ := Classical.not_forall.mp e
  let u := effect w .live
  let v := effect w y
  let d := fun s => effect w s != u
  have m : Routes w d u v := by
    intro s
    change effect w s = _
    have z := k s
    have a₁ := k .live
    have a₂ := k y
    simp [d,u,v,ite_not,apply_ite reduce,flat]
    grind
  exact ⟨d,u,v,m.arc (by simp [u,v,flat,Ne.symm hy]),m⟩

theorem sound (w : List Contact) : Normal (effect w) := by
  rcases classify w with h|h
  · exact .inr h.routes
  exact .inl h

theorem Normal.compile {u : Phase → Phase} (h : Normal u) :
    ∃ w, w.length ≤ 13 ∧ effect w = u := by
  rcases h with ⟨w,k,rfl⟩|⟨f,a,b,e,m⟩
  · have l : w.length ≤ 2 := of_decide_eq_true (List.all_eq_true.mp wide_ranks.2.2 w k)
    exact ⟨w,by omega,rfl⟩
  exact ⟨_,e.steer_length a b,funext fun s => ((e.steer a b) s).trans (m s).symm⟩

theorem effect_iff (u : Phase → Phase) : (∃ w, effect w = u) ↔ Normal u := by
  constructor
  · rintro ⟨w,rfl⟩; exact sound w
  intro h
  obtain ⟨w,_,e⟩ := h.compile
  exact ⟨w,e⟩

end Pinwheel.Collective.Flow.Circle
