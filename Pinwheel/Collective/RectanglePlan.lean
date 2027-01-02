import Pinwheel.Collective.RectangleBlock

/-! Read one group at a time, splitting the labels as evenly as possible. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {offset d : Nat} {ds : List Nat}

def blocks (m k p : Nat) := List.replicate (m-p) k ++ List.replicate p (k+1)

def plan (m k p : Nat) := schedule 0 (blocks m k p)

theorem pieces (u : p ≤ m) : (blocks m k p).length = m ∧ (blocks m k p).sum = k*m+p := by
  rw [blocks,List.length_append,List.sum_append,List.length_replicate,List.length_replicate,
    copies.1,copies.1]
  have h := Nat.sub_add_cancel u
  have e := congrArg (· * k) h
  grind

theorem plusOne : bill ds + ds.length = (ds.map fun d => 2^d).sum := by
  induction ds
  · rfl
  rename_i d ds ih
  have e : 0 < 2^d := Nat.pow_pos (by decide)
  unfold bill at ih ⊢
  simp only [List.length_cons,List.map_cons,List.sum_cons]
  omega

theorem balanced (u : p ≤ m) : bill (blocks m k p) = (m+p)*2^k-m := by
  have h := plusOne (ds:=blocks m k p)
  rw [(pieces u).1,blocks,List.map_append,List.sum_append,List.map_replicate,
    List.map_replicate,copies.1,copies.1,Nat.pow_succ] at h
  have e := congrArg (· * 2^k) (Nat.sub_add_cancel u)
  have b : bill (blocks m k p)+m = (m+p)*2^k := by
    rw [blocks,h]
    grind
  omega

theorem achieve (u : p ≤ m) : Correct (k*m+p) (plan m k p) ∧
    (plan m k p).length = m ∧ offers (plan m k p) = (m+p)*2^k-m := by
  have h := correct (ds:=blocks m k p)
  rw [(pieces u).2] at h
  exact ⟨h,costs.1.trans (pieces u).1,costs.2.trans (balanced u)⟩

theorem withinSeven (e : Correct (k*m+p) ls) (l : ls.length = m) (v : 0 < m)
    (a : p ≤ m) (u : 1 ≤ k) :
    Correct (k*m+p) (plan m k p) ∧ (plan m k p).length = m ∧
    offers (plan m k p) ≤ 7*offers ls := by
  obtain ⟨q,h,w⟩ := achieve (k:=k) a
  rw [w]
  exact ⟨q,h,seven e l v a u⟩

end Pinwheel.Collective.Rectangle
