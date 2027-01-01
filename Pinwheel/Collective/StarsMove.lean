import Pinwheel.Collective.StarsCapacity

/-! All elementary symmetric coefficients improve together when a letter
moves from a longer row to a shorter one. The square cost is just a
termination measure. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat} {s t : Nat}

def NoLarger (xs ys : List Nat) := ∀ k : Int, number xs k ≤ number ys k

def potential (w : List Nat) := (w.map (fun u => u*u)).sum

def Even (w : List Nat) := ∀ u ∈ w, ∀ v ∈ w, u ≤ v+1

theorem NoLarger.front (h : NoLarger xs ys) : NoLarger (u::xs) (u::ys) := by
  intro k
  rw [number,number]
  exact Nat.add_le_add (h _) (Nat.mul_le_mul_left _ (h _))

theorem NoLarger.compare (h : NoLarger xs ys) : capacity xs ≤ capacity ys := by
  exact Nat.le_trans (h _) majorize

theorem two_rows : number (u::v::w) k =
    number w k + (u+v)*number w (k-1) + u*v*number w (k-1-1) := by
  simp only [number,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  omega

theorem permuted (h : xs.Perm ys) : number xs k = number ys k := by
  induction h generalizing k
  · rfl
  · rename_i a l m _ ih
    rw [number,number,ih,ih]
  · rename_i a b l
    rw [two_rows,two_rows,Nat.add_comm a b,Nat.mul_comm a b]
  rename_i x y z _ _ l m
  exact (l (k:=k)).trans m

theorem income (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h
  · rfl
  · simp_all
  · simp only [List.sum_cons]
    omega
  rename_i x y z _ _ l m
  exact l.trans m

theorem exchange (h : v ≤ u) : NoLarger ((u+2)::v::w) ((u+1)::(v+1)::w) := by
  intro k
  rw [two_rows,two_rows,show u+2+v = u+1+(v+1) by omega]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  simp only [Nat.succ_mul,Nat.mul_succ]
  omega

theorem saving (h : v ≤ u) :
    potential ((u+1)::(v+1)::w) < potential ((u+2)::v::w) := by
  simp only [potential,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.mul_succ]
  omega

end Pinwheel.Collective.Stars
