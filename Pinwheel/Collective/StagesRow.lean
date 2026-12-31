import Pinwheel.Collective.BlocksFirst

/-! A frame of vetoes moves the first unscheduled task up to the next veto. -/
namespace Pinwheel.Collective.Stages

variable {k q r i j m n : Nat} {u w : List Bool} {ws : List (List Bool)} {b : Bool}

def advance (w : List Bool) (q : Nat) := q + (w.drop q).idxOf true

def run : List (List Bool) → Nat → Nat
  | [],q => q
  | w::ws,q => run ws (advance w q)

def Uniform (k : Nat) (ws : List (List Bool)) := ∀ w ∈ ws, w.length = k

theorem next (w : List Bool) (q : Nat) : q ≤ advance w q := by
  exact Nat.le_add_right _ _

theorem cap (hq : q ≤ w.length) : advance w q ≤ w.length := by
  have := List.idxOf_le_length (l := w.drop q) (a := true)
  rw [List.length_drop] at this
  unfold advance
  omega

theorem blocked (hi : advance w q < w.length) : w[advance w q]? = some true := by
  unfold advance at *
  have bound : (w.drop q).idxOf true < (w.drop q).length := by rw [List.length_drop]; omega
  rw [← List.getElem?_drop,List.getElem?_eq_getElem bound,List.getElem_idxOf bound]

private theorem before (hi : i < w.idxOf true) : w[i]? = some false := by
  induction w generalizing i
  · simp at hi
  rename_i c w ih
  cases c
  · simp [List.idxOf_cons] at hi
    cases i
    · rfl
    exact ih (by omega)
  simp at hi

theorem free (lo : q ≤ i) (hi : i < advance w q) : w[i]? = some false := by
  unfold advance at hi
  have eq := before (w := w.drop q) (i := i-q) (by omega)
  rwa [List.getElem?_drop,Nat.add_sub_of_le lo] at eq

theorem Uniform.head (h : Uniform k (w::ws)) : w.length = k := by
  exact h _ (by simp)

theorem Uniform.tail (h : Uniform k (w::ws)) : Uniform k ws := by
  exact fun u hu => h u (List.mem_cons_of_mem _ hu)

theorem Uniform.range (h : Uniform k ws) (hq : q ≤ k) : q ≤ run ws q ∧ run ws q ≤ k := by
  induction ws generalizing q
  · exact ⟨Nat.le_refl _,hq⟩
  rename_i w ws ih
  have a : advance w q ≤ k := h.head ▸ cap (w := w) (q := q) (by rw [h.head]; exact hq)
  have := ih h.tail a
  exact ⟨Nat.le_trans (next w _) this.1,this.2⟩

theorem Uniform.final (h : Uniform k ws) : run ws k = k := by
  have := h.range (Nat.le_refl _)
  omega

end Pinwheel.Collective.Stages
