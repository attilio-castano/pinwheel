import Pinwheel.Collective.CatalanSeries

/-! A whole group of anonymous Boolean senders. The empty meet is the identity. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {f g w : Map} {k b i j r s z : Int} {n t : Nat}

def pool : {p : Nat} → (Fin p → Map) → Map
  | 0, _ => id
  | _+1, table => both (table 0) (pool (fun u => table u.succ))

variable {p : Nat} {table : Fin p → Map}

theorem pool.rule (ok : ∀ u, Rule k (table u)) : Rule k (pool table) := by
  induction p
  · exact Rule.id _
  rename_i p ih
  rw [pool]
  exact (ok 0).parallel (ih (fun u => ok u.succ))

theorem pool.le (table : Fin p → Map) (x y) :
    pool table x ≤ y ↔ x ≤ y ∨ ∃ u, table u x ≤ y := by
  induction p
  · simp [pool]
  rename_i p ih
  rw [pool,Fin.exists_fin_succ]
  unfold both
  have := ih (fun u : Fin p => table u.succ)
  rw [show min (table 0 x) (pool (fun u : Fin p => table u.succ) x) ≤ y ↔
    table 0 x ≤ y ∨ pool (fun u : Fin p => table u.succ) x ≤ y by omega,this]
  exact by grind

theorem pool.best (ok : ∀ u, Rule k (table u)) (has : 0 < p) (lo : 0 ≤ i) (hi : i < k) :
    (∃ u, table u i = pool table i) ∧ ∀ u, pool table i ≤ table u i := by
  have less : ∀ u, pool table i ≤ table u i := fun u =>
    (pool.le table i _).mpr (Or.inr ⟨u,Int.le_refl _⟩)
  refine ⟨?_,less⟩
  rcases (pool.le table i _).mp (Int.le_refl _) with full | ⟨u,h⟩
  · let u : Fin p := ⟨0,has⟩
    exact ⟨u,Int.le_antisymm (Int.le_trans ((ok u).valid i lo hi).2 full) (less _)⟩
  exact ⟨u,Int.le_antisymm h (less _)⟩

theorem Frame.group (a : Frame k b n w) (table : Fin p → Map) :
    a.Hold (pool table) t z ↔ ∃ u, a.Hold (table u) t z := by
  constructor
  · rintro ⟨i,j,c,hit,rest⟩
    rcases (pool.le _ _ _).mp hit with le | ⟨u,h⟩
    · have := c.lt; omega
    exact ⟨u,i,j,c,h,rest⟩
  rintro ⟨u,i,j,c,h,rest⟩
  exact ⟨i,j,c,(pool.le _ _ _).mpr (Or.inr ⟨u,h⟩),rest⟩

end Pinwheel.Collective.Catalan
