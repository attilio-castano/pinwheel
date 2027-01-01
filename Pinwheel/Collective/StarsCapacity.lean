import Pinwheel.Collective.StarsCode

/-! Number the vehicles from a single layer. Show the compiler meets both
the population and the weighted bound. -/
namespace Pinwheel.Collective.Stars

variable {n u a d : Nat} {w : List Nat} {x y : Name} {l : Family}
  {v i j : Fin n} {value : Int → Nat}
  {r : Row n} {rs : List (Row n)} {f : Fin n → Name} {k : Int}

def give (e : n ≤ number w k) (i : Fin n) :=
  (layer w k)[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_trans e (Nat.le_of_eq size.symm)))

theorem give_mem (e : n ≤ number w k) : give e i ∈ layer w k := by
  exact List.getElem_mem _

theorem label (e : n ≤ number w k) : Labels w k (give e) := by
  refine ⟨fun _ => (mem_layer.mp (give_mem e)).1,fun _ => (mem_layer.mp (give_mem e)).2,?_⟩
  intro i j b
  have p := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp (distinct (w:=w) (k:=k)))
  have h (i : Fin n) : i.val < (layer w k).length := Nat.lt_of_lt_of_le i.isLt (Nat.le_trans e (Nat.le_of_eq size.symm))
  rcases Nat.lt_trichotomy i.val j.val with z|z|z
  · exact (p _ _ (h i) (h j) z b).elim
  · exact Fin.ext z
  exact (p _ _ (h j) (h i) z b.symm).elim

theorem exact_capacity (p : Proper w) :
    (∃ rs : List (Row n), widths rs = w ∧ Isolates rs) ↔ n ≤ capacity w := by
  constructor
  · rintro ⟨rs,rfl,h⟩
    exact h.limit p
  intro h
  exact ⟨_,widths_code,(label (k:=peak w) h).isolate⟩

theorem value_of_layer (w : List Nat) (k : Int) (value : Int → Nat) :
    ∃ rs : List (Row (number w k)), widths rs = w ∧ Isolates rs ∧
      ((List.finRange (number w k)).map fun i => value (fee rs i)).sum =
        total value (layer w k) := by
  have h := label (k:=k) (w:=w) (Nat.le_refl _)
  refine ⟨_,widths_code,h.isolate,?_⟩
  simp only [h.1.price,h.2.1,attained,List.map_const',List.length_finRange,List.sum_replicate_nat]
  exact Nat.mul_comm _ _

end Pinwheel.Collective.Stars
