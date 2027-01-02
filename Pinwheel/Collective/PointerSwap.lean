import Pinwheel.Collective.RoundsFactorial

/-! Insert a fresh column and swap its value with an arbitrary column. -/
namespace Pinwheel.Collective.Pointer

open Rounds (fact)

variable {m n k q d b i : Nat}

abbrev Table (q : Nat) := Fin q → Fin q

def swap (j x : Fin (q+1)) : Fin (q+1) :=
  if x = 0 then j else if x = j then 0 else x

def extend (j : Fin (q+1)) (f : Table q) : Table (q+1) :=
  fun x => swap j (Fin.cases 0 (fun i => (f i).succ) x)

theorem cancel (j x : Fin (q+1)) : swap j (swap j x) = x := by
  unfold swap
  grind

theorem extendsOnto (j : Fin (q+1)) {f : Table q} (h : Function.Surjective f) :
    Function.Surjective (extend j f) := by
  intro y
  have pre (x : Fin (q+1)) : ∃ i, extend j f i = swap j x := by
    cases x using Fin.cases
    · exact ⟨0,rfl⟩
    · rename_i x
      obtain ⟨i,hi⟩ := h x
      exact ⟨i.succ,by simp [extend,hi]⟩
  simpa [cancel] using pre (swap j y)

theorem component {x y : Fin (q+1)} {f g : Table q}
    (e : extend x f = extend y g) : x = y ∧ f = g := by
  have a : x = y := by simpa [extend,swap] using congrFun e 0
  subst y
  refine ⟨rfl,?_⟩
  funext i
  have t := congrArg (swap x) (congrFun e i.succ)
  simpa [extend,cancel] using t

def choices (pos : 0 < m) (x : Fin (m*n)) : Fin m × Fin n :=
  (⟨x.val % m,Nat.mod_lt _ pos⟩,
   ⟨x.val/m,(Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm n m]; exact x.isLt)⟩)

theorem separate (pos : 0 < m) {x y : Fin (m*n)}
    (p : (choices pos x).1 = (choices pos y).1)
    (q : (choices pos x).2 = (choices pos y).2) :
    x = y := by
  have a : x.val % m = y.val % m := congrArg Fin.val p
  have b : x.val / m = y.val / m := congrArg Fin.val q
  apply Fin.ext
  exact (Nat.mod_add_div x.val m).symm.trans (by rw [a,b,Nat.mod_add_div])

theorem positive (q : Nat) : 0 < fact q := by
  induction q
  · exact Nat.zero_lt_one
  · rw [fact]
    exact Nat.mul_pos (Nat.succ_pos _) (by assumption)

def permute : (q : Nat) → Fin (fact q) → Table q
  | 0, _ => id
  | q+1, x =>
    let z := choices (n:=fact q) (Nat.succ_pos q) x
    extend z.1 (permute q z.2)

theorem onto (q : Nat) (x : Fin (fact q)) : Function.Surjective (permute q x) := by
  induction q
  · exact fun i => ⟨i,rfl⟩
  · rename_i q ih
    exact extendsOnto _ (ih _)

theorem perm_inj (q : Nat) : Function.Injective (permute q) := by
  induction q
  · intro x y _
    apply Fin.ext
    have a : x.val < 1 := x.isLt
    have b : y.val < 1 := y.isLt
    omega
  · rename_i q ih
    intro x y e
    rw [permute,permute] at e
    obtain ⟨a,b⟩ := component e
    exact separate (n:=fact q) (Nat.succ_pos q) a (ih b)

end Pinwheel.Collective.Pointer
