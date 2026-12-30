import Pinwheel.Collective.CatalanShifts

/-! Count actual exchanges by summing the larger labels before each label. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {k d i j r s x y : Int} {a : Map}

variable {H : Matrix} {rs : List Int}

def above (a : Map) (H : Matrix) (i : Int) := H (a i+1) i

def swapCount (a : Map) (r : Int) : Nat := if a (r-1) < a r then 1 else 0

def price (a : Map) : List Int → Nat
  | [] => 0
  | r::rs => swapCount a r + price (deal a r) rs

/-- Twice the sum. Use a running total to treat the two changed positions locally. -/
def Total (k : Int) (a : Map) (H : Matrix) (n : Int) :=
  ∃ s : Map, s 0 = 0 ∧ s k = n ∧ ∀ i, 0 ≤ i → i < k → s (i+1) = s i + 2*above a H i

theorem above.pair (c : Census k a H) (lo : 0 < r) (hi : r < k) :
    above (deal a r) (improve H r) (r-1) + above (deal a r) (improve H r) r =
    above a H (r-1) + above a H r + swapCount a r := by
  have := c.label (r := r-1) (by omega) (by omega)
  have := c.label (r := r) (by omega) hi
  have x := c.diff (a (r-1)+1) (r-1) (by omega) (by omega) (by omega) (by omega)
  have y := c.diff (a r+1) (r-1) (by omega) (by omega) (by omega) (by omega)
  have xr := c.diff (a (r-1)+1) r (by omega) (by omega) (by omega) hi
  have yr := c.diff (a r+1) r (by omega) (by omega) (by omega) hi
  rw [Int.sub_add_cancel,if_neg (by omega)] at x
  rw [Int.sub_add_cancel] at y
  rw [if_neg (by omega)] at yr
  by_cases go : a (r-1) < a r
  · have uv := Int.le_of_lt go
    rw [if_pos (by omega)] at xr
    rw [if_neg (by omega)] at y
    simp only [above,deal,improve,swapCount,Int.max_eq_right uv,Int.min_eq_left uv,
      if_neg (show r-1 ≠ r by omega),if_neg (show r ≠ r-1 by omega),if_pos go,↓reduceIte]
    omega
  have uv := Int.le_of_not_gt go
  simp only [above,deal,improve,swapCount,Int.max_eq_left uv,Int.min_eq_right uv,
    if_neg (show r-1 ≠ r by omega),if_neg (show r ≠ r-1 by omega),if_neg go,↓reduceIte]
  split at y <;> omega

theorem above.other (a H) (l : i ≠ r-1) (h : i ≠ r) :
    above (deal a r) (improve H r) i = above a H i := by
  simp [above,deal,improve,l,h]

theorem Total.step {n : Int} (total : Total k a H n) (c : Census k a H) (lo : 0 < r) (hi : r < k) :
    Total k (deal a r) (improve H r) (n + 2*swapCount a r) := by
  obtain ⟨s,start,finish,tick⟩ := total
  let t := fun i => if i < r then s i else if i = r then
    s (r-1)+2*above (deal a r) (improve H r) (r-1) else s i+2*swapCount a r
  refine ⟨t,by simp [t,lo,start],by simp [t,show ¬k < r by omega,show k ≠ r by omega,finish],?_⟩
  intro i u v
  by_cases l : i = r-1
  · subst i
    simp [t,show r-1 < r by omega]
  by_cases m : i = r
  · subst i
    have prev := tick (r-1) (by omega) (by omega)
    rw [Int.sub_add_cancel] at prev
    have := tick r u v
    have := above.pair c lo hi
    simp only [t,if_neg (show ¬r+1 < r by omega),if_neg (show r+1 ≠ r by omega),↓reduceIte]
    omega
  rw [above.other a H l m]
  have := tick i u v
  unfold t
  split <;> split <;> first | omega | (split <;> omega)

theorem Total.fold {n : Int} (total : Total k a H n) (c : Census k a H) (ok : Valid k rs) :
    Total k (rs.foldl deal a) (rs.foldl improve H) (n + 2*price a rs) := by
  induction rs generalizing a H n
  · simpa [price] using total
  rename_i r rs ih
  obtain ⟨u,v⟩ := ok.head
  have th := ih (total.step c u v) (c.next u v) ok.tail
  rw [price,Int.natCast_add,Int.mul_add,← Int.add_assoc]
  exact th

theorem Total.finish {n : Int} (total : Total k a H n) (c : Census k a H)
    (ready : Packed k H) (pos : 0 ≤ k) : n = k*(k-1) := by
  obtain ⟨s,start,finish,tick⟩ := total
  rw [← finish]
  refine interval (i := 0) (P := fun i => i ≤ k → s i = i*(i-1)) (by simp [start])
    ?_ pos (Int.le_refl _)
  intro t left ih right
  have := ih (by omega)
  rw [tick _ left (by omega)]
  unfold above
  rw [ready.descending c left (by omega),ready _ _ (by omega) (by omega) left (by omega)]
  rw [Int.add_sub_cancel,Int.add_mul,Int.one_mul]
  rw [Int.mul_sub,Int.mul_one] at this
  omega

theorem Complete.count (done : Complete k rs) (ok : Valid k rs) (pos : 0 ≤ k) :
    2*(price id rs : Int) = k*(k-1) := by
  have start : Total k id initial 0 := by
    refine ⟨fun _ => 0,rfl,rfl,?_⟩
    intro i u v; simp only [above,id_eq,initial]; omega
  have c : Census k id initial := Census.initial _
  simpa using (start.fold c ok).finish (c.fold ok) done pos

theorem price.bound (a : Map) (rs : List Int) : price a rs ≤ rs.length := by
  induction rs generalizing a
  · exact Nat.le_refl _
  rename_i r rs ih
  have := ih (deal a r)
  rw [price,List.length_cons]
  unfold swapCount; split <;> omega

theorem Shifts.lower (done : Shifts k rs) (ok : Valid k rs) (pos : 0 ≤ k) :
    k*(k-1) ≤ 2*(rs.length : Int) := by
  rw [← (done.complete ok).count ok pos]
  have := price.bound id rs
  omega

end Pinwheel.Collective.Catalan
