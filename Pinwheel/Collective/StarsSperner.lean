import Pinwheel.Collective.StarsCharges

/-! One complete rank is optimal even if the value of a name is an arbitrary
nonnegative integer function of its rank. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat}
  {x y z : Name} {l : Family} {p q : Name → Bool} {value : Int → Nat} {M : Nat}

def Bound (w : List Nat) (value : Int → Nat) (M : Nat) :=
  ∀ i : Nat, i ≤ w.length → value i * number w i ≤ M

theorem partial_charge (z : Proper w) (h : Inside w l) (d : l.Nodup) (a : Antichain l)
    (b : Bound w value M) (e : n ≤ w.length) :
    due value l n * number w n ≤ mass w n (lit l) * M := by
  induction n
  · rw [Int.natCast_zero,charges,Int.zero_sub,h.begin,Nat.zero_add,bill,Nat.add_mul]
    exact Nat.le_trans (additional h d (b 0 e)) (Nat.le_add_left _ _)
  rename_i n ih
  have p : 0 < number w n := positive z (by omega) (by omega)
  have r := advance p (ih (by omega)) (fraction z (reach a) n)
  rw [charges,Nat.add_mul,bill,Nat.add_mul]
  apply Nat.add_le_add _ (additional h d (b (n+1) e))
  simpa using r

theorem weighted (z : Proper w) (h : Inside w l) (d : l.Nodup) (a : Antichain l)
    (b : Bound w value M) : total value l ≤ M := by
  have p : 0 < number w w.length := positive z (by omega) (by omega)
  have u := partial_charge z h d a b (Nat.le_refl _)
  rw [h.end_at,Nat.mul_comm (total _ _)] at u
  apply Nat.le_of_mul_le_mul_left _ p
  exact Nat.le_trans u (Nat.mul_le_mul_right _ mass_le)

def best (w : List Nat) (value : Int → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let j := best w value n
    if value (↑n+1) * number w (↑n+1) ≤ value j * number w j then j else n+1

def peak (w : List Nat) := best w (fun _ => 1) w.length

def capacity (w : List Nat) := number w (peak w)

theorem most (e : m ≤ n) :
    value m * number w m ≤ value (best w value n) * number w (best w value n) := by
  induction n generalizing m
  · rw [show m = 0 by omega,best]
    exact Nat.le_refl _
  rename_i n ih
  rw [best]
  rcases Nat.eq_or_lt_of_le e with rfl|l
  · split <;> simp only [Int.natCast_add,Int.natCast_one] <;> omega
  have z := ih (Nat.le_of_lt_succ l)
  split
  · exact z
  · rw [Int.natCast_add,Int.natCast_one]
    omega

theorem worth (h : ∀ x ∈ l, rank x = k) :
    total value l = value k * l.length := by
  induction l
  · simp [total]
  rename_i x l ih
  have y := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
  simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,h x List.mem_cons_self]
  rw [Nat.add_comm]
  exact congrArg (· + value k) y

theorem attained :
    total value (layer w k) = value k * number w k := by
  rw [worth (k:=k) (fun _ m => (mem_layer.mp m).2),size]

theorem chosen_optimum (z : Proper w) (h : Inside w l) (d : l.Nodup) (a : Antichain l) :
    total value l ≤ total value (layer w (best w value w.length)) := by
  rw [attained]
  exact weighted z h d a (fun _ e => most e)

theorem total_one : total (fun _ => 1) l = l.length := by
  induction l
  · rfl
  rename_i x l ih
  simp [total] at ih ⊢
  omega

theorem sperner (z : Proper w) (h : Inside w l) (d : l.Nodup) (a : Antichain l) :
    l.length ≤ capacity w := by
  have u := chosen_optimum (value:=fun _ => 1) z h d a
  rw [total_one,total_one,size] at u
  exact u

theorem majorize : number w k ≤ capacity w := by
  by_cases e : k < 0 ∨ (w.length : Int) < k
  · rw [outside e]; exact Nat.zero_le _
  have u := most (value:=fun _ => 1) (w:=w) (m:=k.toNat) (n:=w.length) (by omega)
  rw [show (k.toNat : Int) = k by omega,Nat.one_mul,Nat.one_mul] at u
  exact u

end Pinwheel.Collective.Stars
