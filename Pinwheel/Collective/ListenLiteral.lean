import Pinwheel.Collective.ListenRelay

/-! Counting positives exactly forces each independently rejectable label to own an earlier column. -/
namespace Pinwheel.Collective.Listen

open Assignment (level score Pulse filtered)
open Standings (Field)

variable {ι : Type} {g : List ι} {i j v : ι} {h a : Field ι}
  {xs ys : List (Field ι)} {bs cs ms : List Bool} {d k n m : Nat} {b : Bool}

theorem privateColumn (len : ms.length = xs.length) (size : cs.length = xs.length)
    (zero : hits xs ms cs i = 0) (other : ∀ j ∈ g, j ≠ i → 0 < hits xs ms cs j)
    (p : ∃ j ∈ g, j ≠ i) : ∃ h ∈ xs.dropLast, h i = true ∧ ∀ j ∈ g, j ≠ i → h j = false := by
  induction xs generalizing ms cs
  · obtain ⟨j,m,n⟩ := p
    have l := other j m n
    simp at size
    simp [hits,score,size] at l
  rename_i h xs ih
  cases ms
  · simp at len
  cases cs
  · simp at size
  rename_i b ms c cs
  simp at len size
  rw [hitStep] at zero
  have off : c = false := by cases c <;> simp_all
  subst c
  have paid (j : ι) (m : j ∈ g) (n : j ≠ i) :
      (h j && b) = false ∧ 0 < hits xs ms cs j := by
    have z := other j m n
    rw [hitStep] at z
    cases a : h j && b <;> simp [a] at z ⊢
    exact z
  have nonempty : xs ≠ [] := by
    obtain ⟨j,m,n⟩ := p
    have l := (paid j m n).2
    intro v
    subst xs
    simp at size
    simp [hits,score,size] at l
  rw [List.dropLast_cons_of_ne_nil nonempty]
  cases q : h i && b
  · simp [q] at zero
    obtain ⟨p,m,r,f⟩ := ih len size zero (fun j u w => (paid j u w).2)
    exact ⟨p,List.mem_cons_of_mem _ m,r,f⟩
  · obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp q
    exact ⟨h,List.mem_cons_self,l,fun j a n => by simpa [r] using (paid j a n).1⟩

theorem someoneElse (nodup : g.Nodup) (small : 2 ≤ g.length) (hi : i ∈ g) :
    ∃ j ∈ g, j ≠ i := by
  classical
  have a := List.length_erase_of_mem hi
  obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil (g.erase i) (List.length_pos_iff.mp (by omega))
  exact ⟨j,List.mem_of_mem_erase m,fun e => nodup.not_mem_erase (e ▸ m)⟩

theorem identify (nodup : g.Nodup) (small : 2 ≤ g.length) (free : Exact g xs)
    (hi : i ∈ g) : ∃ h ∈ xs.dropLast, g.find? h = some i := by
  classical
  obtain ⟨ms,cs,len,size,r⟩ := free (fun j => decide (j ≠ i))
  have u : hits xs ms cs i = 0 := by simpa using r i hi
  have w : ∀ j ∈ g, j ≠ i → 0 < hits xs ms cs j := by
    intro j h n
    simp [r j h,n]
  obtain ⟨q,m,p,e⟩ := privateColumn len size u w (someoneElse nodup small hi)
  refine ⟨q,m,?_⟩
  cases f : g.find? q
  · exact False.elim (List.find?_eq_none.mp f i hi p)
  rename_i j
  by_cases a : j = i
  · rw [a]
  have y := e j (List.mem_of_find?_eq_some f) a
  exact False.elim (Bool.noConfusion (y.symm.trans (List.find?_some f)))

theorem exactLimit (nodup : g.Nodup) (small : 2 ≤ g.length) (free : Exact g xs) :
    g.length + 1 ≤ xs.length := by
  have sub : g ⊆ xs.dropLast.filterMap (fun q => g.find? q) :=
    fun _ hi => List.mem_filterMap.mpr (identify nodup small free hi)
  have b := Nat.le_trans (nodup.length_le_of_subset sub) (List.length_filterMap_le _ _)
  rw [List.length_dropLast] at b
  omega

end Pinwheel.Collective.Listen
