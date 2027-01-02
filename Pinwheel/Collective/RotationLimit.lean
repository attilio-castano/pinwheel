import Pinwheel.Collective.RotationSeparate

/-! Sum all first-delivery differences. Terms telescope even across a
permutation with multiple cycles. -/
namespace Pinwheel.Collective.Rotation

open Concept Classical

variable {V M G : Type} {h j k n s b : Nat}
variable {a : V → V} {u : History V M} {x y : Subset V} {v w : V}
    {t : V → Nat} {m : M}

noncomputable def breaks (a : V → V) (t : V → Nat) (xs : List V) :=
  (xs.filter (fun v => decide (Break a t v))).length

variable {xs : List V} {ys : List M}

theorem Dates.sum (d : Dates a u h t) (xs : List V) :
    xs.length + ((xs.map a).map t).sum ≤ (xs.map t).sum + breaks a t xs * (h-1) := by
  unfold breaks; induction xs
  · simp
  rename_i v xs ih; have before := d.positive v; have after := d.fits (a v)
  simp only [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons]
  by_cases cost : Break a t v
  · rw [if_pos (decide_eq_true cost),List.length_cons,Nat.succ_mul]; omega
  rw [if_neg (by simp [cost])]; unfold Break at cost; omega

theorem Cycles.perm (g : Cycles a) (ok : xs.Nodup) (all : ∀ v, v ∈ xs) :
    (xs.map a).Perm xs := by
  have nd : (xs.map a).Nodup := Crossing.image ok (fun _ _ _ _ => @g.inj _ _)
  rw [List.perm_ext_iff_of_nodup nd ok]; intro v
  obtain ⟨w,rfl⟩ := Meeting.onto ok all (Nat.le_refl _) g.inj v
  exact iff_of_true (List.mem_map.mpr ⟨w,all _,rfl⟩) (all _)

theorem sumSame {zs : List V} (eq : zs.Perm xs) (t : V → Nat) :
    (zs.map t).sum = (xs.map t).sum := by
  induction eq <;> simp_all only [List.map_nil,List.map_cons,List.sum_cons,List.sum_nil] <;> omega

theorem lower (g : Cycles a) (p : Solves a u h)
    (ok : xs.Nodup) (all : ∀ v, v ∈ xs) (out : ∀ m, m ∈ ys) :
    xs.length ≤ ys.length * (h-1) := by
  obtain ⟨t,d⟩ := g.dates p
  have sum := d.sum xs; rw [sumSame (g.perm ok all)] at sum
  have cap : breaks a t xs ≤ ys.length := d.separate g p ok out
  exact Nat.le_trans (by omega : xs.length ≤ breaks a t xs * (h-1)) (Nat.mul_le_mul_right _ cap)

theorem bound {a : Fin n → Fin n} {u : History (Fin n) (Fin s)}
    (g : Cycles a) (p : Solves a u h) : n ≤ s*(h-1) := by
  simpa using lower (ys := List.finRange s) g p (List.nodup_finRange _) List.mem_finRange List.mem_finRange

end Pinwheel.Collective.Rotation
