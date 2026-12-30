import Pinwheel.Collective.RotationTime
import Pinwheel.Collective.MeetingOrbit

/-! Distinct breaks in the order of delivery require distinct auxiliary bits,
including in different components. -/
namespace Pinwheel.Collective.Rotation

open Concept Classical

variable {V M G : Type} {h j k n s b : Nat}
variable {a : V → V} {u : History V M} {x y : Subset V} {v w : V}
    {t : V → Nat} {m : M}

/-- Count a separate witness of each obligation in a finite list. -/
theorem separate {A B : Type} {xs : List A} {ys : List B} {rel : A → B → Prop}
    (unique : xs.Nodup)
    (find : ∀ v ∈ xs, ∃ b, b ∈ ys ∧ rel v b)
    (only : ∀ v ∈ xs, ∀ w ∈ xs, ∀ b, rel v b → rel w b → v = w) :
    xs.length ≤ ys.length := by
  obtain ⟨f,ok⟩ := Classical.axiomOfChoice (fun a : {v // v ∈ xs} => find a.val a.property)
  have back : (xs.attach.map Subtype.val).Nodup := by simpa
  have nodup : xs.attach.Nodup := (List.pairwise_map.mp back).imp (fun neq eq => neq (congrArg Subtype.val eq))
  have image : (xs.attach.map f).Nodup := by
    apply Crossing.image nodup; intro v _ w _ eq; apply Subtype.ext
    exact only _ v.property _ w.property _ (ok v).2 (by rw [eq]; exact (ok w).2)
  have sub : xs.attach.map f ⊆ ys := by
    intro b mem; obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem; exact (ok v).1
  simpa using image.length_le_of_subset sub

theorem Mark.neighbor (first : Mark a u t v m) (second : Mark a u t w m)
    (p : Solves a u h) (d : Dates a u h t) (ne : v ≠ w)
    (le : t v ≤ t w) : v = a w := by
  apply byContradiction; intro far
  have sub : below (one v) (cut a w) := by rintro _ rfl; exact ⟨ne,far⟩
  have present := p.mono (Nat.le_of_lt (d.fits v)) sub _ first.1
  exact second.2 (p.advance (Nat.le_succ_of_le le) (d.fits w) _ present)

theorem Mark.conflict (first : Mark a u t (a v) m) (second : Mark a u t (a w) m)
    (g : Cycles a) (p : Solves a u h) (d : Dates a u h t)
    (gap : Break a t v) (le : t (a v) ≤ t (a w)) : v = w := by
  apply byContradiction; intro diff
  have apart : a v ≠ a w := fun eq => diff (g.inj eq)
  have next := g.inj (first.neighbor second p d apart le)
  subst v; have prev := second.neighbor first p d (Ne.symm apart) gap
  exact g.two _ prev.symm

theorem Dates.separate (d : Dates a u h t) (g : Cycles a) (p : Solves a u h)
    {xs : List V} {ys : List M} (nodup : xs.Nodup) (all : ∀ m, m ∈ ys) :
    (xs.filter (fun v => decide (Break a t v))).length ≤ ys.length := by
  apply Rotation.separate (rel := fun v m => Mark a u t (a v) m) (nodup.sublist List.filter_sublist)
  · intro v inside; obtain ⟨b,on⟩ := d.mark g p (of_decide_eq_true (List.mem_filter.mp inside).2)
    exact ⟨b,all _,on⟩
  intro v av w aw m first second; rcases Nat.le_total (t (a v)) (t (a w)) with le|le
  · exact first.conflict second g p d (of_decide_eq_true (List.mem_filter.mp av).2) le
  exact (second.conflict first g p d (of_decide_eq_true (List.mem_filter.mp aw).2) le).symm

end Pinwheel.Collective.Rotation
