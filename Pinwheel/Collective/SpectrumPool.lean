import Pinwheel.Collective.SpectrumFrames

/-! Independent prefixes compute pointwise maxima on a single logical net. -/
namespace Pinwheel.Collective.Spectrum

open Cycle Stages Cadence

variable {g d k K W n i m t j : Nat} {gs us : List Nat} {I : Type}
  {r : I → Nat} {vs : I → List Nat}

def Latest (g : Nat) (r : I → Nat) := (∃ x, r x = g) ∧ ∀ x, r x ≤ g

inductive Peak : List Nat → (I → List Nat) → Prop
  | nil : Peak [] (fun _ => [])
  | cons {g : Nat} {r : I → Nat} {gs : List Nat} {vs : I → List Nat} :
      Latest g r → Peak gs vs → Peak (g::gs) (fun x => r x :: vs x)

theorem bit (W g : Nat) : frame (W+1) g = (decide (0<g) :: frame W (g-1)) := by
  cases g
  · simp [frame,on,off,List.replicate_succ]
  rename_i g
  simp [frame,on,List.replicate_succ]

theorem Latest.shorter (h : Latest g r) : Latest (g-1) (fun x => r x-1) := by
  obtain ⟨x,eq⟩ := h.1
  exact ⟨⟨x,by simp [eq]⟩,fun y => Nat.sub_le_sub_right (h.2 y) _⟩

theorem Latest.pooled (h : Latest g r) (size : g ≤ W) :
    Tally.Overlay (frame W g) (fun x => frame W (r x)) := by
  induction W generalizing g r
  · have empty : ∀ x, r x = 0 := fun x => by have := h.2 x; omega
    rw [show g=0 by omega]
    simp only [empty]
    exact .nil
  rename_i W ih
  have rhs : (fun x => frame (W+1) (r x)) =
    fun x => decide (0 < r x) :: frame W (r x-1) :=
    funext (fun x => bit W (r x))
  rw [bit W g,rhs]
  apply Tally.Overlay.cons _ (ih h.shorter (by omega))
  simp only [decide_eq_true_eq]
  obtain ⟨x,eq⟩ := h.1
  exact ⟨fun pos => ⟨x,eq.symm ▸ pos⟩,fun ⟨y,pos⟩ => Nat.lt_of_lt_of_le pos (h.2 y)⟩

theorem Peak.pooled (h : Peak gs vs) (width : Wide W d gs) :
    Tally.Overlay (encode W gs) (fun x => encode W (vs x)) := by
  induction h
  · exact .nil
  rename_i g _ _ _ head _ ih
  have le := width g (by simp)
  exact (head.pooled (show g ≤ W by omega)).append (ih (fun x hx => width x (by simp [hx])))

end Pinwheel.Collective.Spectrum
