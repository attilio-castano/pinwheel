import Pinwheel.Collective.CoincidencePairs

/-! Independent participation patterns require at least one scheduled offer per coordinate. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot)
variable {n k m p : Nat} {x y z : Label} {l r : List Box}
variable {b : Banks} {bs : List Banks}

def allBoxes (bs : List Banks) := bs.flatMap fun b => b.first ++ b.last

theorem letters : (allBoxes bs).length = pay bs := by
  induction bs
  · rfl
  rename_i b bs ih
  unfold allBoxes pay at ih ⊢
  simp [size,ih,Nat.add_assoc]

theorem sameVote (e : ∀ a ∈ l, a.a x = a.a z) :
    Rectangle.active l x y = Rectangle.active l z y := by
  apply Bool.eq_iff_iff.mpr
  simp only [Rectangle.active,List.any_eq_true,Box.holds,Bool.and_eq_true]
  grind

theorem unseen (h : ∀ r ∈ allBoxes bs, r.a x = r.a z) : parity bs x y = parity bs z y := by
  induction bs
  · rfl
  rename_i b bs ih
  change ∀ r ∈ (b.first ++ b.last) ++ allBoxes bs, r.a x = r.a z at h
  have f := sameVote (y:=y) (l:=b.first) (x:=x) (z:=z) (by grind)
  have a := sameVote (y:=y) (l:=b.last) (x:=x) (z:=z) (by grind)
  simp only [parity,hit,f,a,ih (by grind)]

theorem linear (h : Solves n bs) : n ≤ pay bs := by
  have a : (Rectangle.pattern (allBoxes bs) n).Nodup := by
    apply Rectangle.uniquePatterns
    intro x z u v t
    apply Rectangle.distinct u v
    intro y e
    rw [←h _ _ u e,←h _ _ v e]
    exact unseen (List.map_eq_map_iff.mp t)
  have s : Rectangle.pattern (allBoxes bs) n ⊆ Layers.cube (pay bs) := by
    intro w e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp e
    exact Layers.member.mpr (by rw [Rectangle.signature,List.length_map,letters])
  have f := a.length_le_of_subset s
  rw [Rectangle.pattern,List.length_map,Rectangle.card,Rectangle.card] at f
  exact Nat.le_of_not_lt fun t => Nat.not_lt.mpr f (Nat.pow_lt_pow_right (by decide) t)

end Pinwheel.Collective.Coincidence
