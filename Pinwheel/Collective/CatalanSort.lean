import Pinwheel.Collective.Catalan

/-! Associate a descending adjacent-sort pass to each variable wire slot. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {k d i j r s x y : Int} {a : Map}

/-- Counts of labels ≥ d in the first x positions of a list.
The first label is at position zero. -/
abbrev Matrix := Int → Map

structure Census (k : Int) (a : Map) (H : Matrix) : Prop where
  diff : ∀ d x, 0 ≤ d → d ≤ k → 0 ≤ x → x < k →
    H d (x+1) = H d x + if d ≤ a x then 1 else 0
  left : ∀ d, 0 ≤ d → d ≤ k → H d 0 = 0
  right : ∀ d, 0 ≤ d → d ≤ k → H d k = k-d

def deal (a : Map) (r : Int) (i : Int) :=
  if i = r-1 then max (a (r-1)) (a r) else if i = r then min (a (r-1)) (a r) else a i

def improve (H : Matrix) (r d x : Int) :=
  if x = r then min (H d (r-1) + 1) (H d (r+1)) else H d x

variable {H : Matrix}

theorem Census.initial (k) : Census k id (fun d x => max 0 (x-d)) := by
  constructor
  · intro d x lo hi u v; simp only [id_eq]; split <;> omega
  · intro d lo hi; omega
  intro d lo hi; omega

theorem Census.next (c : Census k a H) (lo : 0 < r) (hi : r < k) :
    Census k (Catalan.deal a r) (improve H r) := by
  constructor
  · intro d x u v start stop
    have first := c.diff d (r-1) u v (by omega) (by omega)
    rw [Int.sub_add_cancel] at first
    have next := c.diff d r u v (by omega) hi
    by_cases l : x = r-1
    · subst x
      simp only [improve,deal,Int.sub_add_cancel,if_neg (show r-1 ≠ r by omega),↓reduceIte]
      split at first <;> split at next <;> split <;> omega
    by_cases z : x = r
    · subst x
      simp only [improve,deal,if_neg (show r+1 ≠ r by omega),if_neg l,↓reduceIte]
      split at first <;> split at next <;> split <;> omega
    simpa [improve,deal,l,z,show x+1 ≠ r by omega] using c.diff d x u v start stop
  · intro d u v; simpa [improve,show 0 ≠ r by omega] using c.left d u v
  intro d u v; simpa [improve,show k ≠ r by omega] using c.right d u v

theorem Census.row (c : Census k a H) (lo : 0 ≤ d) (hi : d ≤ k)
    (start : 0 ≤ r) (le : r ≤ s) (stop : s ≤ k) :
    H d r ≤ H d s ∧ H d s ≤ H d r+(s-r) := by
  refine interval (P := fun s => s ≤ k → H d r ≤ H d s ∧ H d s ≤ H d r+(s-r))
    (by intro; omega) ?_ le stop
  intro t u ih v
  have := ih (by omega)
  rw [c.diff _ _ lo hi (by omega) (by omega)]
  split <;> omega

theorem Census.cap (c : Census k a H) (lo : 0 ≤ d) (hi : d ≤ k)
    (start : 0 ≤ r) (stop : r ≤ k) :
    0 ≤ H d r ∧ H d r ≤ r ∧ H d r ≤ k-d := by
  have := c.row lo hi (Int.le_refl _) start stop
  have := c.row lo hi start stop (Int.le_refl _)
  have := c.left _ lo hi
  have := c.right _ lo hi
  omega

theorem Census.range (c : Census k a H) (lo : 0 ≤ i) (le : i ≤ j) (hi : j ≤ k)
    (start : 0 ≤ r) (stop : r ≤ k) :
    H j r ≤ H i r ∧ H i r ≤ H j r+(j-i) := by
  have grows : ∀ s t, 0 ≤ s → s ≤ t → t ≤ k → H i s-H j s ≤ H i t-H j t := by
    intro s t u v w
    refine interval (P := fun t => t ≤ k → H i s-H j s ≤ H i t-H j t) (by intro; omega) ?_ v w
    intro p u₁ recs v₁
    have := recs (by omega)
    rw [c.diff i p lo (by omega) (by omega) (by omega),
        c.diff j p (by omega) hi (by omega) (by omega)]
    split <;> split <;> omega
  have := grows _ _ (Int.le_refl _) start stop
  have := grows _ _ start stop (Int.le_refl _)
  have := c.left i lo (by omega)
  have := c.left j (by omega) hi
  have := c.right i lo (by omega)
  have := c.right j (by omega) hi
  omega

theorem Census.label (c : Census k a H) (start : 0 ≤ r) (stop : r < k) :
    0 ≤ a r ∧ a r < k := by
  have full := c.diff 0 r (by omega) (by omega) start stop
  have empty := c.diff k r (by omega) (by omega) start stop
  have := c.cap (d := 0) (by omega) (by omega) start (by omega)
  have := c.row (d := 0) (by omega) (by omega) (show 0 ≤ r+1 by omega) (by omega : r+1 ≤ k) (Int.le_refl _)
  have := c.right 0 (by omega) (by omega)
  have := c.cap (d := k) (by omega) (by omega) start (by omega)
  have := c.cap (d := k) (by omega) (by omega) (show 0 ≤ r+1 by omega) (by omega)
  split at full <;> split at empty <;> omega

def Packed (k : Int) (H : Matrix) :=
  ∀ d r, 0 ≤ d → d ≤ k → 0 ≤ r → r ≤ k → H d r = min (k-d) r

theorem Packed.descending (ready : Packed k H) (c : Census k a H) (start : 0 ≤ r) (stop : r < k) :
    a r = k-1-r := by
  have full := c.diff (k-r-1) r (by omega) (by omega) start stop
  have empty := c.diff (k-r) r (by omega) (by omega) start stop
  have shape (d) (lo : 0 ≤ d) (hi : d ≤ k) :
      H d (r+1) = min (k-d) (r+1) ∧ H d r = min (k-d) r :=
    ⟨ready _ _ lo hi (by omega) (by omega),ready _ _ lo hi start (by omega)⟩
  have := shape (k-r-1) (by omega) (by omega)
  have := shape (k-r) (by omega) (by omega)
  split at full <;> split at empty <;> omega

end Pinwheel.Collective.Catalan
