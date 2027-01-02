import Pinwheel.Collective.FiveMeter

/-! Four logical inputs can occupy any four of the five physical
positions. Rank counts distinct outputs. A fixed merge loses at most one. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {n m : Nat} {x : SetOf n} {u v : Op}

abbrev Four := Fin 4 → Digit

variable {f g : Four}

def image (f : Four) :=
  (List.finRange 5).filter fun q => (List.finRange 4).any (fun i => f i == q)

def rank (f : Four) := (image f).length

def merge : Op := Transform.collapse 4 0

@[simp] theorem occurs {q : Digit} : q ∈ image f ↔ ∃ i, f i = q := by
  simp [image,List.mem_finRange]

theorem uniqueImage (f : Four) : (image f).Nodup := by
  exact (List.nodup_finRange _).filter _

theorem rankBound (f : Four) : rank f ≤ 4 := by
  have subset : image f ⊆ (List.finRange 4).map f := by
    intro q h
    obtain ⟨i,rfl⟩ := occurs.mp h
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  simpa [rank] using (uniqueImage f).length_le_of_subset subset

theorem rankOfInjection (inj : Function.Injective f) : rank f = 4 := by
  have nd : ((List.finRange 4).map f).Nodup := List.Pairwise.map _
    (fun _ _ ne eq => ne (inj eq)) (List.nodup_finRange _)
  have subset : (List.finRange 4).map f ⊆ image f := by
    intro q h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact occurs.mpr ⟨i,rfl⟩
  exact Nat.le_antisymm (rankBound _) (by simpa [rank] using nd.length_le_of_subset subset)

theorem rankPerm (inj : Function.Injective u) (f : Four) :
    rank (u ∘ f) = rank f := by
  have nd : ((image f).map u).Nodup := List.Pairwise.map _
    (fun _ _ ne eq => ne (inj eq)) (uniqueImage _)
  have images : ((image f).map u).Perm (image (u ∘ f)) := by
    apply (List.perm_ext_iff_of_nodup nd (uniqueImage _)).mpr
    intro q
    simp [Function.comp_def]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩
      exact ⟨i,h⟩
    rintro ⟨i,h⟩
    exact ⟨_,⟨i,rfl⟩,h⟩
  simpa [rank] using images.length_eq.symm

theorem loseAtMostOne (f : Four) : rank f ≤ rank (merge ∘ f) + 1 := by
  have subset : image f ⊆ 4 :: image (merge ∘ f) := by
    intro q h
    obtain ⟨i,rfl⟩ := occurs.mp h
    by_cases eq : f i = 4
    · exact List.mem_cons.mpr (Or.inl eq)
    exact List.mem_cons.mpr (Or.inr (occurs.mpr ⟨i,by simp [merge,Transform.collapse,eq]⟩))
  exact (uniqueImage f).length_le_of_subset subset

end Pinwheel.Collective.Five
