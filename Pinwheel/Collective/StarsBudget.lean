import Pinwheel.Collective.StarsEven

/-! Two fixed comparisons are paid on every publication row. Unused
letter budget can be spent in the first nonempty row. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat} {s t : Nat}

def design (s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => evenRows (n+1) (s-2*(n+1))

def FitsBudget (s : Nat) (w : List Nat) := Proper w ∧ cost w ≤ s

theorem cost_formula : cost w = w.sum + 2*w.length := by
  induction w
  · rfl
  rename_i u w ih
  simp only [cost,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
  omega

theorem raise_row (e : u ≤ v) : NoLarger (u::w) (v::w) := by
  intro k
  rw [number,number]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _

theorem add_letters (e : w.sum ≤ s) (p : 0 < w.length) :
    NoLarger w (evenRows w.length s) := by
  cases w
  · contradiction
  rename_i u w
  let d := u + (s - (u::w).sum)
  have h : (d::w).sum = s := by simp [d] at *; omega
  have y := canonical (d::w)
  rw [h,List.length_cons] at y
  exact fun i => Nat.le_trans (raise_row (v:=d) (show u ≤ d by unfold d; omega) i) (y i)

theorem FitsBudget.count (z : FitsBudget s w) : w.length ≤ s/3 := by
  have h := sum_low z.1
  have p := z.2
  rw [cost_formula] at p
  omega

theorem choose_widths (e : cost w ≤ s) : NoLarger w (design s w.length) := by
  rw [cost_formula] at e
  cases w
  · exact fun _ => Nat.le_refl _
  rename_i u w
  rw [List.length_cons,design]
  rw [List.length_cons] at e
  exact add_letters (by omega) (by simp)

theorem count_even (p : 0 < n) :
    (evenRows n s).length = n ∧ (evenRows n s).sum = s := by
  have q := Nat.mod_lt s p
  have h := Nat.div_add_mod s n
  have y := congrArg (· * (s/n)) (show n-s%n+s%n = n by omega)
  rw [Nat.add_mul] at y
  simp only [evenRows,List.length_append,List.length_replicate,List.sum_append,List.sum_replicate_nat,Nat.mul_succ]
  omega

theorem even_proper (q : n ≤ s) (h : 0 < n) : Proper (evenRows n s) := by
  have a : 1 ≤ s/n := (Nat.le_div_iff_mul_le h).mpr (by simpa using q)
  intro u m
  simp [evenRows] at m
  grind

theorem design_cost (e : n ≤ s/3) : FitsBudget s (design s n) ∧ (design s n).length = n := by
  cases n
  · simp [design,FitsBudget,Proper,cost]
  rename_i n
  have p := count_even (s:=s-2*(n+1)) (Nat.succ_pos n)
  rw [design]
  refine ⟨⟨even_proper (by omega) (by omega),?_⟩,p.1⟩
  rw [cost_formula,p.1,p.2]
  omega

end Pinwheel.Collective.Stars
