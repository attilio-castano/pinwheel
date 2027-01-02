import Pinwheel.Collective.CatalanWaves

/-! Every uniform shift is enough to test a layout, even with arbitrary coding. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {k d i j r s x y : Int} {a : Map}

variable {H : Matrix} {f : Map} {rs : List Int} {vs : List Bool}

def Bound (k d : Int) (H : Matrix) (f : Map) :=
  ∀ i, d ≤ i → i < k → ∀ x, 0 ≤ x → x ≤ k → f i < x → i-d < H d x

def Reaches (k d : Int) (rs : List Int) (vs : List Bool) (f : Map) :=
  ∀ i, d ≤ i → i < k → wave rs vs (f i) = i-d

theorem Reaches.strict (now : Reaches k d rs vs f) (lo : d ≤ i) (lt : i < j) (hi : j < k) :
    f i < f j := by
  apply Int.lt_of_not_ge
  intro le
  have o := wave.sorted rs vs _ _ le
  rw [now j (by omega) hi,now i lo (by omega)] at o
  omega

theorem Bound.cut (c : Census k a H) (lo : 0 ≤ d) (hi : d < k)
    (limit : Bound k d H f) (left : 0 < r) (right : r < k) (v : Bool)
    (reach : Reaches k d rs vs (fun i => gate r v (f i))) :
    Bound k d (improve H r) (fun i => gate r v (f i)) := by
  intro i u z x b e moved
  dsimp only at moved
  unfold improve
  split
  · subst x
    have upper := limit i u z (r+1) (by omega) (by omega) (by unfold gate at moved; split at moved <;> omega)
    by_cases first : i = d
    · have := c.cap lo (by omega) (show 0 ≤ r-1 by omega) (by omega); omega
    have before := reach.strict (i := i-1) (j := i) (by omega) (by omega) z
    have previous : f (i-1) < r-1 := by
      have l : gate r v (f (i-1)) < r-1 := by omega
      unfold gate at l; split at l <;> omega
    have := limit (i-1) (by omega) (by omega) (r-1) (by omega) (by omega) previous
    omega
  apply limit _ u z _ b e
  unfold gate at moved
  split at moved <;> omega

theorem Bound.transmit (c : Census k a H) (lo : 0 ≤ d) (hi : d < k)
    (limit : Bound k d H f) (ok : Valid k rs) (len : vs.length = rs.length)
    (reach : Reaches k d rs vs f) :
    Bound k d (rs.foldl improve H) (fun i => i-d) := by
  induction rs generalizing a H f vs
  · intro i u z x b e before
    refine limit i u z x b e ?_
    have := reach i u z
    change f i = i-d at this
    rw [this]; exact before
  rename_i r rs ih
  cases vs
  · simp at len
  rename_i v vs
  obtain ⟨u,v₁⟩ := ok.head
  exact ih (c.next u v₁) (limit.cut c lo hi u v₁ v (rs := rs) (vs := vs) reach) ok.tail
    (by simpa using len) reach

theorem Shifts.complete (ok : Valid k rs) (haveAll : Shifts k rs) : Complete k rs := by
  intro d x lo hi left right
  have c : Census k id initial := Census.initial k
  have := (c.fold ok).cap lo hi left right
  by_cases empty : d = k ∨ x = 0
  · omega
  obtain ⟨vs,len,reach⟩ := haveAll d lo (by omega)
  have start : Bound k d initial id := by
    intro i u v y a₁ a₂ prior
    simp only [initial,id_eq] at *
    omega
  have last := start.transmit c lo (by omega) ok len reach
  have lower := last (min (k-d) x - 1 + d) (by omega) (by omega) x left right (by dsimp; omega)
  omega

theorem Complete.universal (ok : Valid k rs) (ready : Complete k rs) : Universal k rs := by
  intro f good
  exact ⟨_,write.length _ _ _ _,fun _ lo hi => ready.correct ok good lo hi⟩

theorem test (ok : Valid k rs) : Shifts k rs ↔ Universal k rs := by
  exact ⟨fun h => (h.complete ok).universal ok,Universal.shifts⟩

end Pinwheel.Collective.Catalan
