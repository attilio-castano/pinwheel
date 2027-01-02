import Pinwheel.Collective.CatalanSort

/-! Compile one optional veto into one adjacent comparison. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {k d i j r s x y : Int} {a : Map}

variable {H : Matrix} {f : Map}

/-- An ordered cut r separates r-1 and r. Levels can only drop. -/
def gate (r : Int) (hold : Prop) [Decidable hold] (u : Int) :=
  if u = r ∧ hold then r-1 else u

/-- On a swap charge exactly one rule threshold. No swap needs no veto. -/
def veto (a : Map) (H : Matrix) (r : Int) (f : Map) :=
  let x := a (r-1)
  let j := H (x+1) r
  x < a r ∧ f (j+x+1) ≤ j

instance (a H r f) : Decidable (veto a H r f) := by
  unfold veto
  exact inferInstance

def applyCut (a : Map) (H : Matrix) (r : Int) (f : Map) (u : Int) :=
  gate r (veto a H r f) u

def charge (a : Map) (H : Matrix) (r : Int) : Int × Int :=
  let x := a (r-1)
  let j := H (x+1) r
  (j+x+1,j)

theorem charged (c : Census k a H) (lo : 0 < r) (hi : r < k) (swap : a (r-1) < a r) :
    Cell k (charge a H r).1 (charge a H r).2 := by
  have := c.label (r := r-1) (by omega) (by omega)
  have d := c.diff (a (r-1)+1) r (by omega) (by omega) (by omega) hi
  rw [if_pos (by omega)] at d
  have := c.cap (d := a (r-1)+1) (by omega) (by omega) (show 0 ≤ r+1 by omega) (by omega)
  have := c.cap (d := a (r-1)+1) (by omega) (by omega) (show 0 ≤ r by omega) (by omega)
  simp only [charge]
  constructor <;> omega

theorem veto.yes (c : Census k a H) (ok : Rule k f) (lo : 0 < r) (hi : r < k)
    (low : 0 ≤ i) (high : i < k) (stable : H (i-f i) r = f i)
    (crosses : a (r-1) < i-f i) (over : i-f i ≤ a r) : veto a H r f := by
  have := ok.valid i low high
  have := c.label (r := r-1) (by omega) (by omega)
  have := c.range (i := a (r-1)+1) (j := i-f i) (by omega) (by omega) (by omega)
    (show 0 ≤ r by omega) (by omega)
  unfold veto
  dsimp only
  refine ⟨by omega,Int.le_trans (ok.mono _ i (by omega) (by omega) high) (by omega)⟩

theorem veto.no (c : Census k a H) (ok : Rule k f) (lo : 0 < r) (hi : r < k)
    (low : 0 ≤ i) (high : i < k) (stable : H (i-f i) r = f i)
    (solid : i-f i ≤ a (r-1)) : ¬veto a H r f := by
  rintro ⟨swap,holds⟩
  have := ok.valid i low high
  have := c.label (r := r-1) (by omega) (by omega)
  have near := charged c lo hi swap
  simp only [charge] at near
  have := c.range (i := i-f i) (j := a (r-1)+1) (by omega) (by omega) (by omega)
    (show 0 ≤ r by omega) (by omega)
  have ordered := ok.mono i _ low (by omega) near.high
  have left := c.diff (i-f i) (r-1) (by omega) (by omega) (by omega) (by omega)
  rw [Int.sub_add_cancel,if_pos solid] at left
  have right := c.diff (a (r-1)+1) (r-1) (by omega) (by omega) (by omega) (by omega)
  rw [Int.sub_add_cancel,if_neg (by omega)] at right
  have := c.range (i := i-f i) (j := a (r-1)+1) (by omega) (by omega) (by omega)
    (show 0 ≤ r-1 by omega) (by omega)
  omega

theorem improve.stable (c : Census k a H) (ok : Rule k f) (lo : 0 < r) (hi : r < k)
    (low : 0 ≤ i) (high : i < k) (stable : H (i-f i) s = f i) :
    improve H r (i-f i) (applyCut a H r f s) = f i := by
  by_cases hit : s = r
  · subst s
    have := ok.valid i low high
    have left := c.diff (i-f i) (r-1) (by omega) (by omega) (by omega) (by omega)
    rw [Int.sub_add_cancel] at left
    have right := c.diff (i-f i) r (by omega) (by omega) (by omega) hi
    by_cases yes : veto a H r f
    · have below : ¬i-f i ≤ a (r-1) := fun h => veto.no c ok lo hi low high stable h yes
      rw [if_neg below] at left
      simp only [applyCut,gate,and_self,yes,↓reduceIte,improve,if_neg (show r-1 ≠ r by omega)]
      omega
    simp only [applyCut,gate,yes,and_false,↓reduceIte,improve]
    have := veto.yes c ok lo hi low high stable
    have short : i-f i ≤ a (r-1) ∨ a r < i-f i := by
      by_cases a₁ : i-f i ≤ a (r-1)
      · exact Or.inl a₁
      exact Or.inr (Int.lt_of_not_ge (fun h => yes (this (by omega) h)))
    split at left <;> split at right <;> omega
  simpa [improve,applyCut,gate,hit] using stable

theorem gate.range (q : Prop) [Decidable q] (pos : 0 < r) (lo : 0 ≤ x) (hi : x < k) :
    0 ≤ gate r q x ∧ gate r q x < k := by
  unfold gate
  split <;> omega

theorem gate.sorted (r : Int) (q : Prop) [Decidable q] :
    Sorted (gate r q) := by
  intro u v le
  by_cases same : u = v
  · rw [same]; exact Int.le_refl _
  unfold gate
  split <;> split <;> omega

end Pinwheel.Collective.Catalan
