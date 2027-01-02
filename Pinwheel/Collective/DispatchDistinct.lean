import Pinwheel.Collective.DispatchCodes
import Pinwheel.Collective.DispatchSets

/-! Only use the comparisons forced by ordinary pricing and the need to avoid
simultaneous appointments. In particular assume no order between different names. -/
namespace Pinwheel.Collective.Dispatch

variable {n s a b d z j m k t : Nat} {i v : Fin n} {x y : Fin (2^s)}
  {r u : Price s} {F : Format n s}

structure ExactBids (F : Format n s) : Prop where
  fit : ∀ i u, F.bid i u + 1 < 2^F.width
  price : ∀ r, F.fallback (some r) + 1 < 2^F.width
  refuses : ∀ i u r, u.val < r.val → F.bid i u < F.fallback (some r)
  accepts : ∀ i u r, r.val ≤ u.val → F.fallback (some r) < F.bid i u
  different : ∀ i j u w, i ≠ j → F.bid i u ≠ F.bid j w

theorem Good.exact (z : Good F) : ExactBids F := by
  refine ⟨z.bid_fit,fun _ => z.fallback_fit _,fun i u r => (z.below i u r).mpr,
    fun i u r => (z.above i u r).mpr,?_⟩
  intro i j u w ne eq
  have x := (not_congr (z.priority i j u w)).mp (Nat.not_lt_of_ge (Nat.le_of_eq eq.symm))
  have y := (not_congr (z.priority j i w u)).mp (Nat.not_lt_of_ge (Nat.le_of_eq eq))
  have h := congrArg (· % n) (Nat.le_antisymm (Nat.le_of_not_gt y) (Nat.le_of_not_gt x))
  apply ne
  simpa [Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Fin.ext_iff] using h

theorem ExactBids.scores (z : ExactBids F) (h : x.val < y.val) : F.bid i x < F.bid i y := by
  exact Nat.lt_trans (z.refuses i x y.castSucc h) (z.accepts i y _ (Nat.le_refl _))

theorem ExactBids.identity (z : ExactBids F) (e : F.bid i x = F.bid v y) : i = v ∧ x = y := by
  have q := Classical.byContradiction fun d => z.different i v x y d e
  subst v
  refine ⟨rfl,Fin.ext ?_⟩
  rcases Nat.lt_trichotomy x.val y.val with b|b|b
  · exact False.elim (Nat.ne_of_lt (z.scores b) e)
  · exact b
  exact False.elim (Nat.ne_of_lt (z.scores b) e.symm)

theorem ExactBids.prices (z : ExactBids F) (i : Fin n) (l : r.val < u.val) :
    F.fallback (some r) < F.fallback (some u) := by
  let x : Fin (2^s) := ⟨r.val,by omega⟩
  exact Nat.lt_trans (z.accepts i x _ (Nat.le_refl _)) (z.refuses i x u l)

theorem ExactBids.separate (z : ExactBids F) : F.bid i x ≠ F.fallback (some r) := by
  rcases Nat.lt_or_ge x.val r.val with e|e
  · exact Nat.ne_of_lt (z.refuses _ _ _ e)
  exact (Nat.ne_of_lt (z.accepts _ _ _ e)).symm

def encodeBid (F : Format n s) (w : Fin (n*2^s)) :=
  F.bid (firstIndex (Nat.two_pow_pos _) w) (secondIndex (Nat.two_pow_pos _) w)

def labels (F : Format n s) : Fin (n*2^s + (2^s+1)) → Nat :=
  Fin.addCases (encodeBid F) (fun u => F.fallback (some u))

theorem ExactBids.names (z : ExactBids F) : Function.Injective (encodeBid F) := by
  intro i j q
  obtain ⟨e,h⟩ := z.identity q
  exact (cat_indices (Nat.two_pow_pos _) i).symm.trans
    ((congr (congrArg cat e) h).trans (cat_indices _ j))

theorem ExactBids.all (z : ExactBids F) (i : Fin n) : Function.Injective (labels F) := by
  intro v w e
  cases v using Fin.addCases <;> cases w using Fin.addCases <;>
    simp only [labels,Fin.addCases_left,Fin.addCases_right] at e
  · exact congrArg (Fin.castAdd _) (z.names e)
  · exact False.elim (z.separate e)
  · exact False.elim (z.separate e.symm)
  rename_i r u
  rcases Nat.lt_trichotomy r.val u.val with a|a|a
  · exact False.elim (Nat.ne_of_lt (z.prices i a) e)
  · exact congrArg (Fin.natAdd _) (Fin.ext a)
  exact False.elim (Nat.ne_of_lt (z.prices i a) e.symm)

theorem space (f : Fin k → Nat) (h : Function.Injective f) (fit : ∀ j, f j < m) :
    k ≤ m := by
  let l := (List.finRange k).map f
  have d : l.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun {_ _} ne e => ne (h e)) (List.nodup_finRange _)
  have s : l ⊆ List.range m := by
    intro x e
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
    exact List.mem_range.mpr (fit j)
  simpa [l] using d.length_le_of_subset s

theorem ExactBids.minimum (z : ExactBids F) (i : Fin n) :
    2^s*(n+1)+1 < 2^F.width := by
  have c : ∀ j, labels F j < 2^F.width-1 := by
    intro j
    cases j using Fin.addCases <;> simp only [labels,Fin.addCases_left,Fin.addCases_right]
    · rename_i y
      have h : encodeBid F y + 1 < 2^F.width := z.fit _ _
      omega
    · rename_i y
      have h := z.price y
      omega
  have := space _ (z.all i) c
  rw [Nat.mul_succ,Nat.mul_comm]
  have p := Nat.two_pow_pos F.width
  omega

end Pinwheel.Collective.Dispatch
