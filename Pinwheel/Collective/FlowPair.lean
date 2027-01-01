import Pinwheel.Collective.FlowVote
import Pinwheel.Collective.RevivalLive

/-! One hold, two layouts. Even an oracle deciding when a negative reply
means release cannot put back a missing pair of ready sites, except by
making every site ready. Include the helpers in this test. -/
namespace Pinwheel.Collective.Flow

open Duplex
open Revival (Live)

variable {ι κ : Type} {g : List ι} {i j : ι} {s : Live ι}
  {t u : Live ι → Live ι}

def thin (t : Live ι → Live ι) :=
  (∀ x, t x = x ∨ t x = Revival.full) ∨
  ∃ i j, ∀ x, t x i = true → t x j = true → t x = Revival.full

def single (g : List ι) (v : Vote ι) (wake : Live ι → Bool) (x : Live ι) : Live ι :=
  if g.any (fun i => x i && v.speakers i) then fun j => x j && !v.listeners j
  else if wake x then Revival.full else x

theorem thin_comp (h : thin t) (k : thin u) : thin (fun x => u (t x)) := by
  rcases k with k|⟨i,j,e⟩
  · rcases h with h|⟨i,j,e⟩
    · left
      intro x
      rcases k (t x) with r|r
      · dsimp only
        rw [r]
        exact h x
      exact .inr r
    right
    refine ⟨i,j,?_⟩
    intro x
    dsimp only
    rcases k (t x) with r|r <;> rw [r]
    · exact e x
    simp
  right
  exact ⟨i,j,fun x => e (t x)⟩

theorem thin_single (g : List ι) (v : Vote ι) (wake : Live ι → Bool) : thin (single g v wake) := by
  by_cases q : ∃ i ∈ g, v.speakers i = true
  · obtain ⟨i,m,z⟩ := q
    by_cases r : ∃ j, v.listeners j = true
    · obtain ⟨j,d⟩ := r
      right
      refine ⟨i,j,?_⟩
      intro x
      have a (e : x i = true) : g.any (fun i => x i && v.speakers i) = true :=
        List.any_eq_true.mpr ⟨i,m,by simp [e,z]⟩
      unfold single
      split
      · simp [d]
      split <;> grind
    left
    intro x
    have e (j : ι) : v.listeners j = false := by grind
    simp [single,e]
    grind
  left
  intro x
  have a : g.any (fun i => x i && v.speakers i) = false := by
    simp
    grind
  simp [single,a]
  grind

end Pinwheel.Collective.Flow
