import Pinwheel.Collective.CoincidenceAlphabet

/-! Even the negative and zero tests of every block can use just the one alphabet. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot Spans chunk)
open Layers (cube member)
variable {n m k p d e s : Nat} {ds : List Nat} {x y : Label}
  {fs gs : List (Label → Bool)} {r : Box} {b : Banks} {bs : List Banks}

theorem supports (sub : symbols s ds ⊆ fs) (h : s+ds.sum = n) (l : ds.length = 2*m) :
    Enough n fs (pack s ds) := by
  induction m generalizing ds s
  · have e : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ds
    simp [Enough,pack,interleave]
  rename_i m ih
  cases ds <;> simp at l
  rename_i d ds
  cases ds <;> simp at l
  · omega
  rename_i e ds
  simp only [List.sum_cons,←Nat.add_assoc] at h
  rw [symbols,symbols] at sub
  have u : basis s d ⊆ fs := fun _ t => sub (List.mem_append_left _ t)
  have v : basis (s+d) e ⊆ fs := fun _ t =>
    sub (List.mem_append_right _ (List.mem_append_left _ t))
  have z : symbols (s+d+e) ds ⊆ fs := fun _ t =>
    sub (List.mem_append_right _ (List.mem_append_right _ t))
  have a := ih z h (by omega)
  intro l p r t
  simp only [pack,interleave,two,List.mem_cons] at p
  rcases p with rfl|rfl|p
  · rcases List.mem_append.mp t with t|t
    · exact checks u (by omega) (.inl t)
    exact checks v (by omega) (.inl t)
  · rcases List.mem_append.mp t with t|t
    · exact checks u (by omega) (.inr t)
    exact checks v (by omega) (.inr t)
  exact a _ p _ t

theorem sharedBudget (a : p ≤ 2*m) :
    Enough (k*(2*m)+p) (symbols 0 (Rectangle.blocks (2*m) k p)) (plan m k p) ∧
    (symbols 0 (Rectangle.blocks (2*m) k p)).length = (2*m+p)*2^k := by
  obtain ⟨l,h⟩ := Rectangle.pieces (k:=k) a
  exact ⟨supports (fun _ t => t) (by omega) l,numLetters.trans (priceBlocks a)⟩

end Pinwheel.Collective.Coincidence
