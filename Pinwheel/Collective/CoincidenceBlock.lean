import Pinwheel.Collective.CoincidenceOpposite

/-! Give a pair of consecutive blocks to each coincidence slot. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot)
variable {n k m p : Nat} {x y z : Label} {l r : List Box}
variable {b : Banks} {bs : List Banks}
open Layers (cube member)
open Rectangle (chunk group groupActive groupSize)
variable {s d e : Nat} {ds : List Nat}

def pack (s : Nat) : List Nat → List Banks
  | d::e::ds => two s d e :: pack (s+d+e) ds
  | _ => []

theorem packLaw (a : ds.length = 2*m) (h : s+ds.sum = x.length) :
    parity (pack s ds) x y = dot (x.drop s) (y.drop s) := by
  induction m generalizing ds s
  · have e : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ds
    simp at h
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq h.symm)]
    rfl
  rename_i m ih
  cases ds <;> simp at a
  rename_i d ds
  cases ds <;> simp at a
  · omega
  rename_i e ds
  simp only [List.sum_cons,←Nat.add_assoc] at h
  rw [pack,parity,pairLaw (by omega),ih (by omega) h]
  simp only [chunk,←List.drop_drop,Bool.xor_assoc]
  rw [←Rectangle.dotStep,←Rectangle.dotStep]

theorem packPrice (a : ds.length = 2*m) :
    (pack s ds).length = m ∧ pay (pack s ds)+2*m = 2*(ds.map fun d => 2^d).sum := by
  induction m generalizing ds s
  · have e : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ds
    exact ⟨rfl,rfl⟩
  rename_i m ih
  cases ds <;> simp at a
  rename_i d ds
  cases ds <;> simp at a
  · omega
  rename_i e ds
  obtain ⟨u,v⟩ := ih (s:=s+d+e) (ds:=ds) (by omega)
  have h := pairCost (s:=s) (d:=d) (e:=e)
  unfold pay at v ⊢
  simp only [pack,List.length_cons,List.map_cons,List.sum_cons,u]
  exact ⟨trivial, by grind⟩

end Pinwheel.Collective.Coincidence
