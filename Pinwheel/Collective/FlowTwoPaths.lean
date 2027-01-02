import Pinwheel.Collective.FlowPriorities

/-! After the final question a nonempty free set can shrink the roster,
or an empty one can be replaced by its complement at a wake. -/
namespace Pinwheel.Collective.Flow.Four

open Screen

variable {ι : Type} {g : List ι} {x y a : Mask ι} {i j d : ι}
  {w v : List (Mask ι)} {f : Mask ι → Mask ι}

def down (g : List ι) (w : List (Mask ι)) (x : Mask ι) : Mask ι :=
  fun i => x i && !top g w x i

def up (g : List ι) (v : List (Mask ι)) (x : Mask ι) : Mask ι :=
  opposite (top g v (opposite x))

def path (g : List ι) (w v : List (Mask ι)) (x y : Mask ι) :=
  (active x ∧ y = down g w x) ∨ y = up g v x

structure Paths (g : List ι) (w v : List (Mask ι)) (f : Mask ι → Mask ι) : Prop where
  source : ∀ x, x ≠ nobody → path g w v x (f x)
  existsSource : ∀ y, ∃ x, path g w v x y

def Side (v : List (Mask ι)) (d : ι) := ∀ i j, i ≠ d → j ≠ d → tied v i j

theorem only_up (c : Covers g) (u : top g w everybody d = true)
    (p : path g w v x y) (h : y d = true) : y = up g v x := by
  rcases p with ⟨_,rfl⟩|e
  · simp [down] at h
    have e := best c u h.1 (fun _ _ => rfl)
    simp [e] at h
  exact e

theorem tie (c : Covers g) (u : top g w everybody d = true)
    (p : Paths g w v f) : Side v d := by
  intro i j hi hj
  classical
  let y : Mask ι := fun k => decide (k ≠ i ∧ k ≠ j)
  obtain ⟨x,t⟩ := p.existsSource y
  have z := only_up c u t (by simp [y,Ne.symm hi,Ne.symm hj])
  have eq (k : ι) : top g v (opposite x) k = true ↔ y k = false := by
    rw [z]
    simp [up,opposite]
  exact winners c ((eq i).mpr (by simp [y])) ((eq j).mpr (by simp [y]))

theorem survivor [DecidableEq ι] (h : up g v x ≠ opposite (solo d)) (z : x j = false) :
    ∃ i, i ≠ d ∧ top g v (opposite x) i = true := by
  obtain ⟨k,m⟩ := remains (g:=g) (w:=v) (x:=opposite x) ⟨j,by simp [opposite,z]⟩
  apply Classical.byContradiction
  intro u
  apply h
  have a : k = d := Classical.byContradiction (fun e => u ⟨k,e,m⟩)
  subst k
  unfold up
  congr 1
  funext l
  by_cases b : l = d
  · simp [b,m,solo]
  have e := Bool.eq_false_iff.mpr (fun t => u ⟨l,b,t⟩)
  simp [e,solo,b]

theorem side_add [DecidableEq ι] (c : Covers g) (q : Side v d)
    (h : up g v x ≠ opposite (solo d)) (z : x j = false) (e : up g v x j = true) :
    j = d ∧ (∃ i, i ≠ d ∧ ¬tied v i d) := by
  obtain ⟨k,p,m⟩ := survivor h z
  have a : ¬tied v k j := by
    intro l
    have t := join c m l (by simp [opposite,z])
    simp [up,t,opposite] at e
  have y : j = d := Classical.byContradiction (fun n => a (q _ _ p n))
  subst j
  exact ⟨rfl,k,p,a⟩

theorem side_pay [DecidableEq ι] (c : Covers g) (q : Side v d)
    (h : up g v x ≠ opposite (solo d)) (z : x d = false)
    (u : ∃ i, i ≠ d ∧ ¬tied v i d) : up g v x d = true := by
  obtain ⟨i,p,l⟩ := u
  obtain ⟨k,t,m⟩ := survivor h z
  suffices b : top g v (opposite x) d = false by simp [up,opposite,b]
  apply Bool.eq_false_iff.mpr
  intro e
  apply l
  intro a r
  exact (q i k p t a r).trans (winners c m e a r)

end Pinwheel.Collective.Flow.Four
