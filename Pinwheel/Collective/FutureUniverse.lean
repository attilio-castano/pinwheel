import Pinwheel.Collective.FutureProjection

/-! Any finite lattice as the future classes of a single Boolean on
raw AND words. No extra source types or private labels. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}
variable {u v : I → Nat} {d : (I → Nat) → A}

def Same (k : Nat) (f : (I → Nat) → Prop) (u v : I → Nat) :=
  ∀ w, Legal k w → (f (combine u w) ↔ f (combine v w))

def Displays (L : Order A) (d : (I → Nat) → A) (q : (I → Nat) → Prop) (k : Nat) :=
  Raw L d k ∧ ∀ u v, Legal k u → Legal k v → (Same k q u v ↔ d u = d v)

theorem Raw.same (r : Raw L d k) (ok : Separates L f) :
    Displays L d (f ∘ d) k := by
  refine ⟨r,?_⟩
  intro u v a b
  unfold Same
  simp only [Function.comp_apply]
  constructor
  · intro same
    apply ok
    intro x
    obtain ⟨w,h,rfl⟩ := r.onto x
    rw [← r.merge _ _ a h,← r.merge _ _ b h]
    exact same w h
  intro eq w h
  rw [r.merge _ _ a h,r.merge _ _ b h,eq]

theorem displays (finite : FinitePins I) :
    (∃ d : (I → Nat) → A, ∃ q, Displays L d q k) ↔ Nonempty (Packing L.dual I k) := by
  refine ⟨fun ⟨_,_,h⟩ => h.1.pack finite,?_⟩
  rintro ⟨p⟩
  exact ⟨_,_,(project.raw p).same (color.separates L)⟩

theorem finitePoints (L : Order A) : FinitePins (Point L) := by
  let convert := fun x => if h : Irred L x then some (⟨x,h⟩ : Point L) else none
  refine ⟨L.elems.filterMap convert,?_⟩
  intro j
  exact List.mem_filterMap.mpr ⟨j.val,L.all _,dif_pos j.property⟩

theorem universal (L : Order A) :
    FinitePins (Point L.dual) ∧ ∃ d : (Point L.dual → Nat) → A, ∃ q, Displays L d q 1 := by
  refine ⟨finitePoints _,?_⟩
  rw [displays (finitePoints _),Packing.binary]
  exact ⟨id,fun _ _ eq => eq⟩

end Pinwheel.Collective.Future
