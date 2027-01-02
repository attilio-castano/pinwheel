import Pinwheel.Collective.CoincidenceBlock

/-! The block construction is within six of every static coincidence schedule at the same horizon. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot)
variable {n k m p : Nat} {x y z : Label} {l r : List Box}
variable {b : Banks} {bs : List Banks}

open Rectangle (blocks pieces)

def plan (m k p : Nat) := pack 0 (blocks (2*m) k p)

theorem priceBlocks (a : p ≤ n) : ((blocks n k p).map fun d => 2^d).sum = (n+p)*2^k := by
  rw [blocks,List.map_append,List.sum_append,List.map_replicate,List.map_replicate,
    Rectangle.copies.1,Rectangle.copies.1,Nat.pow_succ]
  have e := congrArg (· * 2^k) (Nat.sub_add_cancel a)
  grind

theorem achieve (a : p ≤ 2*m) : Solves (k*(2*m)+p) (plan m k p) ∧
    (plan m k p).length = m ∧ pay (plan m k p) + 2*m = 2*(2*m+p)*2^k := by
  obtain ⟨l,t⟩ := pieces (k:=k) a
  obtain ⟨r,v⟩ := packPrice (s:=0) l
  rw [priceBlocks a,←Nat.mul_assoc] at v
  refine ⟨?_,r,v⟩
  intro x y u _
  rw [plan,packLaw l (by omega),List.drop_zero,List.drop_zero]

theorem withinSix (h : Solves (k*(2*m)+p) bs) (l : bs.length = m) (v : 0 < m)
    (a : p ≤ 2*m) (u : 1 ≤ k) : Solves (k*(2*m)+p) (plan m k p) ∧
    (plan m k p).length = m ∧ pay (plan m k p) ≤ 6*pay bs := by
  obtain ⟨e,i,b⟩ := achieve (k:=k) a
  have z := six h l v a u
  exact ⟨e,i,by omega⟩

end Pinwheel.Collective.Coincidence
