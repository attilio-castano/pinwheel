import Pinwheel.Collective.FiveRank

/-! Split a duplicate into the unused position. This keeps all
the old outputs in the image and gains a new one. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {n m : Nat} {x : SetOf n} {u v : Op}
variable {f g : Four} {a b : Digit} {i j : Fin 4}

def exceptOne (i : Fin 4) := (List.finRange 4).filter (· != i)

def separate (f : Four) (i : Fin 4) (a : Digit) : Four :=
  fun j => if j = i then a else f j

theorem spare (f : Four) : ∃ a : Digit, a ∉ image f := by
  apply Classical.byContradiction
  intro no
  have sub : List.finRange 5 ⊆ image f := by
    intro q _
    exact Classical.byContradiction (fun h => no ⟨q,h⟩)
  have large := (List.nodup_finRange 5).length_le_of_subset sub
  rw [List.length_finRange] at large
  have := rankBound f
  unfold rank at this
  omega

theorem collision (ne : i ≠ j) (eq : f i = f j) (u : Digit)
    (mem : u ∈ image f) : ∃ t, t ≠ i ∧ f t = u := by
  obtain ⟨t,rfl⟩ := occurs.mp mem
  by_cases same : t = i
  · subst t
    exact ⟨j,Ne.symm ne,eq.symm⟩
  exact ⟨t,same,rfl⟩

theorem fullRank (bound : 4 ≤ rank f) : Function.Injective f := by
  intro i j eq
  apply Classical.byContradiction
  intro ne
  have sub : image f ⊆ (exceptOne i).map f := by
    intro q mem
    obtain ⟨t,diff,rfl⟩ := collision ne eq q mem
    exact List.mem_map.mpr ⟨t,by simp [exceptOne,List.mem_finRange,diff],rfl⟩
  have three : ∀ i, (exceptOne i).length = 3 := by decide +kernel
  have le := (uniqueImage _).length_le_of_subset sub
  rw [List.length_map,three] at le
  unfold rank at bound
  omega

theorem gains (ne : i ≠ j) (eq : f i = f j) (fresh : a ∉ image f) :
    rank f + 1 ≤ rank (separate f i a) := by
  have nd := List.nodup_cons.mpr (And.intro fresh (uniqueImage _))
  apply nd.length_le_of_subset
  intro q mem
  apply occurs.mpr
  rcases List.mem_cons.mp mem with rfl | h
  · exact ⟨i,by simp [separate]⟩
  obtain ⟨t,diff,rfl⟩ := collision ne eq _ h
  exact ⟨t,by simp [separate,diff]⟩

end Pinwheel.Collective.Five
