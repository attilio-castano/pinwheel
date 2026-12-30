import Pinwheel.Collective.SynthesisMotion

/-! A single sequence for all starting stages. -/
namespace Pinwheel.Collective.Synthesis

variable {f c w : Map} {k r m i j z : Int} {n t : Nat}

variable (a : Model k r m f c w)

noncomputable def Model.row (n t : Nat) (j : Int) := max (a.peak t j) (f j-n+t)

theorem Model.start (ok : Fits f c w n) : a.row n 0 = id := by
  funext j
  simp only [row, a.zero, id_eq]
  have := ok.fast j
  omega

theorem Model.finish (ok : Fits f c w n) : a.row n n = f := by
  funext j
  unfold row
  have := (a.attained n j).fits a.unit ok
  omega

theorem Model.rowPeriod (n t) : Period k k (a.row n t) := by
  intro j
  unfold row
  rw [a.period, a.turn]
  omega

theorem Model.rowGap (n t) (le : i ≤ j) : c j-c i ≤ a.row n t j - a.row n t i := by
  unfold row
  have := a.apart t le
  have := a.gap le
  omega

theorem Model.rowMove (n t j) :
    a.row n t j ≤ a.row n (t+1) j ∧ a.row n (t+1) j ≤ a.row n t j+1 := by
  unfold row
  have := a.move t j
  omega

theorem Model.rowAdvance (n t j) : advance w (a.row n t j) ≤ a.row n (t+1) j := by
  have next := a.lower t (Int.le_refl j)
  unfold row
  by_cases eq : max (a.peak t j) (f j-n+t) = a.peak t j
  · rw [eq]; omega
  have := advance.range w (max (a.peak t j) (f j-n+t))
  omega

private theorem Model.merged (le : i ≤ j) (eq : a.row n t i = a.row n t j) :
    a.row n (t+1) i = a.row n (t+1) j := by
  have gap := a.rowGap n t le
  have small := a.cuts.sorted _ _ le
  have same : c i = c j := by omega
  have endEq := a.flat le same
  have forward := a.rowGap n (t+1) le
  suffices a.peak (t+1) j ≤ a.row n (t+1) i by unfold row at *; omega
  obtain ⟨h,hj,_,source⟩ := a.witness t j
  by_cases left : h ≤ i
  · have := a.lower t left; unfold row; omega
  have := a.cuts.sorted i h (by omega)
  have := a.cuts.sorted _ _ hj
  have closer : a.peak t h ≤ a.row n t i := by
    rw [eq]
    have := a.apart t hj
    unfold row; omega
  have := advance.sorted w _ _ closer
  have := a.rowAdvance n t i
  omega

theorem Model.agree (eq : a.row n t i = a.row n t j) :
    a.row n (t+1) i = a.row n (t+1) j := by
  rcases Int.le_total i j with le | ge
  · exact a.merged le eq
  exact (a.merged ge eq.symm).symm

def Model.stay (n t : Nat) (x : Int) : Prop :=
  ∃ j, a.row n t j = x ∧ a.row n (t+1) j = x

open Classical in
noncomputable def Model.letter (n t : Nat) (x : Int) := if a.stay n t x then x else x+1

theorem Model.stayTurn (n t x) : a.stay n t (x+k) ↔ a.stay n t x := by
  constructor
  · rintro ⟨j,p,q⟩
    exact ⟨j-k, by rw [(a.rowPeriod _ _).back, p]; omega, by rw [(a.rowPeriod _ _).back, q]; omega⟩
  rintro ⟨j,p,q⟩
  exact ⟨j+k, by rw [a.rowPeriod, p], by rw [a.rowPeriod, q]⟩

theorem Model.date (n t) : Date k w (a.letter n t) := by
  constructor
  · intro x; unfold letter; split <;> omega
  · intro x force
    unfold letter
    split
    · rename_i stay
      obtain ⟨j,p,q⟩ := stay
      have := a.rowAdvance n t j
      simp [p,q,advance,force] at this
      omega
    rfl
  intro x
  unfold letter
  have agree := a.stayTurn n t x
  split
  · rename_i here
    rw [if_pos (agree.mp here)]
  rename_i away
  rw [if_neg (mt agree.mpr away)]
  omega

theorem Model.step (n t j) : a.letter n t (a.row n t j) = a.row n (t+1) j := by
  unfold letter
  split
  · rename_i stay
    obtain ⟨i,p,q⟩ := stay
    exact q.symm.trans (a.agree p)
  rename_i moving
  have ne : a.row n (t+1) j ≠ a.row n t j := fun h => moving ⟨j,rfl,h⟩
  have := a.rowMove n t j
  omega

theorem Model.word (t : Nat) (ok : Fits f c w n) : Realizes k w (a.row n t) t := by
  induction t
  · rw [a.start ok]; exact ⟨[],rfl,by simp,rfl⟩
  rename_i t ih
  obtain ⟨ds,len,valid,eq⟩ := ih
  refine ⟨ds++[a.letter n t],by simp [len],?_,?_⟩
  · intro d hd
    simp only [List.mem_append,List.mem_singleton] at hd
    rcases hd with h | rfl
    · exact valid d h
    exact a.date n t
  funext j
  rw [append,eq]
  exact a.step n t j

theorem sufficient (a : Model k r m f c w) (ok : Fits f c w n) : Realizes k w f n := by
  have := a.word n ok
  rwa [a.finish ok] at this

theorem exactLength (a : Model k r m f c w) : Realizes k w f n ↔ Fits f c w n := by
  exact ⟨necessary a, sufficient a⟩

/-- If a map is feasible, shorten it to any duration covering all
its displacements. Longer durations need the second inequality. -/
theorem shorten (a : Model k r m f c w) (existsWord : Realizes k w f n)
    (le : t ≤ n) (fast : ∀ j, f j ≤ j+t) : Realizes k w f t := by
  apply sufficient a
  refine ⟨fast,?_⟩
  intro i j ij count
  have := (necessary a existsWord).slow i j ij count
  omega

end Pinwheel.Collective.Synthesis
