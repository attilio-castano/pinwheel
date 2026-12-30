import Pinwheel.Collective.RetryPrices

/-! A single lost distinction on either side removes the order
restriction on the two price sums, for any panel size k ≥ 3. -/
namespace Pinwheel.Collective.Retry

open Transform (collapse)

variable {k : Nat} {i j : Fin k} {x y : Price k} {f g : Map k}

def point (i : Fin k) (a : Int) : Price k := fun q => if q = i then a else 0

private theorem one_price (i : Fin k) (a : Int) (xs : List (Fin k)) :
    (xs.map (point i a)).sum = xs.count i * a := by
  induction xs
  · simp
  rename_i j xs ih
  rw [List.map_cons,List.sum_cons,ih,List.count_cons]
  by_cases e : j = i
  · simp [point,e,Int.add_mul,Int.add_comm]
  simp [point,e]

theorem amount_point (i : Fin k) (a : Int) : amount (point i a) = a := by
  rw [amount,one_price,List.Nodup.count (List.nodup_finRange k)]
  simp

theorem amount_free : amount (free : Price k) = 0 := by
  exact (amount_fixed k 0).trans (Int.mul_zero _)

theorem skip (ne : i ≠ j) (a : Int) (q : Fin k) :
    point i a (collapse i j q) = 0 := by
  simp [point,collapse]
  grind

theorem bypass (hk : 3 ≤ k) (ne : i ≠ j) (a : Int) :
    Offers (collapse i j) id free (point i a) ∧ Offers id (collapse i j) (point i a) free := by
  have both := prices_id (x := point i a) (y := point i a) hk (Int.le_refl _)
  constructor
  · apply ((plain hk (collapse i j) id).seq both).change <;> intro q <;> simp [free,skip ne]
  apply ((plain hk id (collapse i j)).seq both).change <;> intro q <;> simp [free,skip ne]

theorem collision (lost : ¬Function.Injective f) :
    ∃ i j, i ≠ j ∧ f ∘ collapse i j = f := by
  have pair : ∃ i j, i ≠ j ∧ f i = f j := by
    apply Classical.byContradiction
    intro none
    exact lost fun {i j} eq => Classical.byContradiction fun ne => none ⟨i,j,ne,eq⟩
  obtain ⟨i,j,ne,eq⟩ := pair
  refine ⟨i,j,ne,?_⟩
  funext q
  simp only [Function.comp_apply,collapse]
  split <;> grind

theorem after (hk : 3 ≤ k) {l r : Map k} (p : Offers l r x y) (f g : Map k) :
    Offers (f ∘ l) (g ∘ r) x y := by
  exact (p.seq (plain hk f g)).change (fun _ => Int.add_zero _) (fun _ => Int.add_zero _)

theorem sufficient (hk : 3 ≤ k) (ok : Permitted f g x y) : Offers f g x y := by
  by_cases first : Function.Injective f
  · by_cases second : Function.Injective g
    · exact after hk (prices_id hk (ok first second)) f g
    obtain ⟨i,j,ne,e⟩ := collision second
    have p := (bypass hk ne (amount x-amount y)).2
    have v := after hk (adjust (x := x) (y := y) hk p (by rw [amount_point,amount_free]; omega)) f g
    rw [e] at v
    exact v
  obtain ⟨i,j,ne,e⟩ := collision first
  have p := (bypass hk ne (amount y-amount x)).1
  have v := after hk (adjust (x := x) (y := y) hk p (by rw [amount_point,amount_free]; omega)) f g
  rw [e] at v
  exact v

theorem law (hk : 3 ≤ k) : Offers f g x y ↔ Permitted f g x y := by
  exact ⟨necessary hk,sufficient hk⟩

end Pinwheel.Collective.Retry
