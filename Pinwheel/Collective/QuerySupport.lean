import Pinwheel.Collective.QueryRows

/-! Minimal places where a row first matters. A support can introduce
more than one row. Smaller supports supply exactly the remaining rows. -/
namespace Pinwheel.Collective.Query

open Classical

variable {A : Type} {n k m : Nat}
variable {p q s t : Rows n} {f : Rows n → A} {i j : Fin n}

noncomputable def elems (s : Rows n) := (List.finRange n).filter fun i => decide (s i)

noncomputable def size (s : Rows n) := (elems s).length

def Private (f : Rows n → A) (s : Rows n) (i : Fin n) :=
  matters f s i ∧ ∀ p, Sub p s → matters f p i → p = s

def Support (f : Rows n → A) (s : Rows n) := ∃ i, Private f s i

theorem elems.mem : i ∈ elems s ↔ s i := by
  simp [elems]

theorem elems.nodup (s : Rows n) : (elems s).Nodup := by
  exact (List.nodup_finRange n).filter _

theorem Sub.elems (a : Sub p s) : (Query.elems p).Sublist (Query.elems s) := by
  have eq : (Query.elems s).filter (fun i => decide (p i)) = Query.elems p := by
    unfold Query.elems
    rw [List.filter_filter]
    congr 1
    funext i
    by_cases h : p i
    · simp [h,a i h]
    simp [h]
  exact eq ▸ List.filter_sublist

theorem Sub.size (a : Sub p s) : Query.size p ≤ Query.size s := by
  exact a.elems.length_le

theorem Sub.tight (a : Sub p s) (b : Query.size s ≤ Query.size p) : p = s := by
  have eq := a.elems.eq_of_length_le b
  apply a.anti
  intro i h
  apply Query.elems.mem.mp
  rwa [eq,Query.elems.mem]

theorem matters.origin (h : matters f s i) : ∃ p, Sub p s ∧ Private f p i := by
  induction count : size s using Nat.strongRecOn generalizing s with
  | ind r ih =>
    by_cases small : ∃ p, Sub p s ∧ matters f p i ∧ p ≠ s
    · obtain ⟨p,a,b,c⟩ := small
      have lt : size p < size s := Nat.lt_of_not_le fun ge => c (a.tight ge)
      obtain ⟨q,d,e⟩ := ih (size p) (by omega) b rfl
      exact ⟨q,d.trans a,e⟩
    exact ⟨s,Sub.rfl s,h,fun p a b => byContradiction fun c => small ⟨p,a,b,c⟩⟩

theorem Support.full (h : Support f s) : matters f s = s := by
  obtain ⟨i,a,b⟩ := h
  exact b _ (fun _ y => y.on) a.still

theorem Support.smaller (u : Support f p) (v : Private f s i) (a : Sub p s)
    (ne : p ≠ s) : ¬ p i := by
  intro mem
  exact ne (v.2 p a (u.full.symm ▸ mem))

theorem covers : matters f s i ↔ ∃ p, Sub p s ∧ Support f p ∧ p i := by
  constructor
  · intro h
    obtain ⟨p,a,b⟩ := h.origin
    exact ⟨p,a,⟨i,b⟩,b.1.on⟩
  rintro ⟨p,a,b,c⟩
  exact matters.mono f a _ (b.full.symm ▸ c)

theorem labelled (u : Support f s) :
    Private f s i ↔ s i ∧ ∀ p, Support f p → Sub p s → p ≠ s → ¬ p i := by
  refine ⟨fun v => ⟨v.1.on,fun _ w => w.smaller v⟩,?_⟩
  rintro ⟨si,avoid⟩
  refine ⟨u.full.symm ▸ si,?_⟩
  intro p a b
  obtain ⟨q,c,d,y⟩ := covers.mp b
  have eq : q = s := byContradiction fun e => avoid _ d (c.trans a) e y
  exact a.anti (eq ▸ c)

theorem mergeLabels {B : Type} {g : Rows n → B} :
    Private (fun p => (f p,g p)) s i ↔
      (Private f s i ∨ Private g s i) ∧
      ∀ p, Sub p s → Private f p i ∨ Private g p i → p = s := by
  constructor
  · rintro ⟨yes,only⟩
    have min (p : Rows n) (sub : Sub p s) (on : matters f p i ∨ matters g p i) : p = s :=
      only p sub (matters.product.mpr on)
    refine ⟨?_,fun p a b => min p a (b.imp And.left And.left)⟩
    rcases matters.product.mp yes with x | x
    · exact Or.inl ⟨x,fun p a b => min p a (Or.inl b)⟩
    exact Or.inr ⟨x,fun p a b => min p a (Or.inr b)⟩
  rintro ⟨hit,first⟩
  refine ⟨matters.product.mpr (hit.imp And.left And.left),?_⟩
  intro p sub on
  apply sub.anti
  rcases matters.product.mp on with u | v
  · obtain ⟨q,a,b⟩ := u.origin
    exact first q (a.trans sub) (Or.inl b) ▸ a
  obtain ⟨q,a,b⟩ := v.origin
  exact first q (a.trans sub) (Or.inr b) ▸ a

end Pinwheel.Collective.Query
