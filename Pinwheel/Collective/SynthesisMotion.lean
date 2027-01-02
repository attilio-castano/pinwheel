import Pinwheel.Collective.Synthesis

/-! The least possible position at each time, subject to the required separations. -/
namespace Pinwheel.Collective.Synthesis

variable {f c w : Map} {k r m i j z : Int} {n t : Nat}

theorem boundedMaximum {P : Int → Prop} (start : P j) (top : ∀ z, P z → z ≤ j+t) :
    ∃ x, P x ∧ ∀ z, P z → z ≤ x := by
  induction t
  · exact ⟨j,start,fun z h => by simpa using top z h⟩
  rename_i t ih
  by_cases hit : P (j+t.succ)
  · exact ⟨_,hit,top⟩
  apply ih
  intro z h
  have := top z h
  have ne : z ≠ j+t.succ := by rintro rfl; exact hit h
  omega

private theorem Model.hasPeak (a : Model k r m f c w) (t : Nat) (j : Int) :
    ∃ x, Bound c w t j x ∧ ∀ z, Bound c w t j z → z ≤ x := by
  exact boundedMaximum (Bound.start _ _ _ _) (fun _ h => h.top a.cuts)

noncomputable def Model.peak (a : Model k r m f c w) (t : Nat) (j : Int) :=
  Classical.choose (a.hasPeak t j)

variable (a : Model k r m f c w)

theorem Model.attained (t j) : Bound c w t j (a.peak t j) := by
  exact (Classical.choose_spec (a.hasPeak t j)).1

theorem Model.greatest (h : Bound c w t j z) : z ≤ a.peak t j := by
  exact (Classical.choose_spec (a.hasPeak t j)).2 _ h

theorem Model.range (t j) : j ≤ a.peak t j ∧ a.peak t j ≤ j+t := by
  exact ⟨a.greatest (Bound.start _ _ _ _), (a.attained t j).top a.cuts⟩

theorem Model.zero (j) : a.peak 0 j = j := by
  have := a.range 0 j
  omega

theorem Model.move (t j) : a.peak t j ≤ a.peak (t+1) j ∧ a.peak (t+1) j ≤ a.peak t j+1 := by
  constructor
  · obtain ⟨i,le,hi,stop⟩ := a.attained t j
    exact a.greatest ⟨i,le,by omega,stop⟩
  obtain ⟨i,le,hi,stop⟩ := a.attained (t+1) j
  have := a.unit.sorted (a.peak (t+1) j-1) (a.peak (t+1) j) (by omega)
  have h : a.peak (t+1) j-1 ≤ a.peak t j := a.greatest ⟨i,le,by omega,by omega⟩
  omega

theorem Model.force (t j) (eq : w (a.peak t j+1) = w (a.peak t j)) :
    a.peak (t+1) j = a.peak t j+1 := by
  apply Int.le_antisymm (a.move t j).2
  obtain ⟨i,le,hi,stop⟩ := a.attained t j
  exact a.greatest ⟨i,le,by omega,by omega⟩

theorem Model.apart (t) (le : i ≤ j) : c j-c i ≤ a.peak t j-a.peak t i := by
  have nonneg := a.cuts.sorted _ _ le
  obtain ⟨h,lo,hi,stop⟩ := a.attained t i
  have := a.unit.bound (show a.peak t i ≤ a.peak t i + (c j-c i) by omega)
  have e : a.peak t i + (c j-c i) ≤ a.peak t j := a.greatest ⟨h,by omega,by omega,by omega⟩
  omega

theorem Period.back (p : Period k r c) (j : Int) : c (j-k) = c j-r := by
  have := p (j-k)
  rw [Int.sub_add_cancel] at this
  omega

theorem Model.period (t) : Period k k (a.peak t) := by
  intro j
  apply Int.le_antisymm
  · obtain ⟨h,le,hi,stop⟩ := a.attained t (j+k)
    have e : a.peak t (j+k)-k ≤ a.peak t j := by
      apply a.greatest
      refine ⟨h-k,by omega,?_,?_⟩
      · rw [a.rank.back]; rw [a.rank] at hi; omega
      rw [a.waits.back, a.waits.back, a.rank.back]; rw [a.rank] at stop; omega
    omega
  obtain ⟨h,le,hi,stop⟩ := a.attained t j
  apply a.greatest
  refine ⟨h+k,by omega,?_,?_⟩
  · rw [a.rank, a.rank]; omega
  rw [a.waits, a.waits, a.rank, a.rank]; omega

/-- First half of the update. Move only if waiting is forbidden. -/
def advance (w : Map) (x : Int) := if w (x+1) = w x then x+1 else x

theorem advance.range (w : Map) (x : Int) : x ≤ advance w x ∧ advance w x ≤ x+1 := by
  unfold advance
  split <;> omega

theorem advance.sorted (w : Map) : Sorted (advance w) := by
  intro i j le
  by_cases eq : i = j
  · exact eq ▸ Int.le_refl _
  have := advance.range w i
  have := advance.range w j
  omega

theorem Model.lower (t) (le : i ≤ j) : advance w (a.peak t i) + (c j-c i) ≤ a.peak (t+1) j := by
  have := a.apart (t+1) le
  have := a.move t i
  unfold advance
  split
  · rename_i eq; have := a.force t i eq; omega
  omega

private theorem Model.source (b : Bound c w (t+1) j z) :
    ∃ i, i ≤ j ∧ z ≤ advance w (a.peak t i) + (c j-c i) := by
  obtain ⟨h,le,hi,stop⟩ := b
  by_cases early : z ≤ h
  · have := a.range t j; have := advance.range w (a.peak t j); exact ⟨j,by omega,by omega⟩
  suffices ∀ j, h ≤ j → z ≤ h+(c j-c h)+(↑t+1) → w z-w h ≤ c j-c h →
      ∃ i, i ≤ j ∧ z ≤ advance w (a.peak t i) + (c j-c i) from this j le (by omega) stop
  refine interval (i := h) (P := fun x => ∀ j, h ≤ j → x ≤ h+(c j-c h)+(↑t+1) →
    w x-w h ≤ c j-c h → ∃ i, i ≤ j ∧ x ≤ advance w (a.peak t i) + (c j-c i)) ?_ ?_ (by omega)
  · intro y _ _ _
    have := a.range t y; have := advance.range w (a.peak t y); exact ⟨y,by omega,by omega⟩
  intro x lo ih y hy dist count
  by_cases free : w (x+1) = w x
  · have b : x ≤ a.peak t y := a.greatest ⟨h,hy,by omega,by omega⟩
    have := advance.sorted w _ _ b
    rw [show advance w x = x+1 by simp [advance,free]] at this
    exact ⟨y,by omega,by omega⟩
  have rising : c h < c y := by have := a.unit.sorted _ _ lo; have := a.unit x; omega
  obtain ⟨l,left,right,cut⟩ := a.cuts.previous hy rising
  have := a.unit x
  obtain ⟨i,small,bound⟩ := ih l left (by omega) (by omega)
  exact ⟨i,by omega,by omega⟩

theorem Model.rankBound (a : Model k r m f c w) : r ≤ k := by
  have := a.cuts.bound (show 0 ≤ 0+k by have := a.positive; omega)
  rw [a.rank] at this
  omega

theorem advance.period (p : Period k m w) : Period k k (advance w) := by
  intro j
  unfold advance
  rw [show j+k+1 = j+1+k by omega, p, p]
  split <;> split <;> omega

/-- The exact recurrence. Take the greatest propagated lower bound
from the last k positions, including j itself. -/
theorem Model.witness (t j) : ∃ i, i ≤ j ∧ j < i+k ∧
    a.peak (t+1) j = advance w (a.peak t i) + (c j-c i) := by
  obtain ⟨i,le,hi⟩ := a.source (a.attained (t+1) j)
  generalize e : (j-i).toNat = b
  induction b using Nat.strongRecOn generalizing i
  rename_i b ih
  by_cases doneHere : j < i+k
  · exact ⟨i,le,doneHere,Int.le_antisymm hi (a.lower t le)⟩
  have := a.positive
  apply ih ((j-(i+k)).toNat) (by omega) (i+k) (by omega) _ rfl
  rw [a.period, advance.period a.waits, a.rank]
  have := a.rankBound
  omega

end Pinwheel.Collective.Synthesis
