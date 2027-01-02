import Pinwheel.Collective.DispatchQuestion

/-! Recognize existence and uniqueness of a winner without trusting a particular tie schedule. -/
namespace Pinwheel.Collective.Dispatch

variable {n s j k t m b L : Nat} {v : Fin n} {x y : Matrix n s} {a : Pool n}
  {r : Price s} {d : Plan s} {u w : Word} {f : Test}

def value (x : Matrix n s) (j : Nat) (i : Fin n) :=
  (x i j).val*n+i.val

def feasible (x : Matrix n s) (j : Nat) (a : Pool n) (r : Price s) (v : Fin n) :=
  a v = true ∧ r.val ≤ (x v j).val

variable {i : Fin n} {p : Offer s}

theorem blocks {b a : Nat} (z : b < a) (h : j < n) :
    b*n+j < a*n+k := by
  have e := Nat.mul_le_mul_right n z
  rw [Nat.succ_mul] at e
  omega

theorem earlier {b a : Nat} (h : j < n) (l : k < n) :
    b*n+j < a*n+k ↔ b < a ∨ (b = a ∧ j < k) := by
  rcases Nat.lt_trichotomy b a with z|z|z
  · exact iff_of_true (blocks z h) (.inl z)
  · simp [z]
  · have y : a*n+k < b*n+j := blocks z l
    omega

theorem wins_iff : better x j i v = true ↔ value x j v < value x j i := by
  simp [better,value,earlier v.isLt i.isLt,Fin.ext_iff,Fin.lt_def]

theorem higher (h : (x v j).val < (x i j).val) : value x j v < value x j i := by
  exact blocks h v.isLt

theorem takes_iff : takes x j a (some r) v = true ↔
    feasible x j a r v ∧ ∀ i, a i = true → value x j i ≤ value x j v := by
  unfold takes
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',feasible]
  refine and_congr_right fun _ => ?_
  rw [←Bool.not_eq_true]
  simp [List.any_eq_true,wins_iff]

theorem take_unique (l : takes x j a p v = true) (t : takes x j a p i = true) : i = v := by
  cases p
  · contradiction
  obtain ⟨⟨u,_⟩,h⟩ := takes_iff.mp l
  obtain ⟨⟨w,_⟩,b⟩ := takes_iff.mp t
  have e := congrArg (· % n) (Nat.le_antisymm (h i w) (b v u))
  simpa [value,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt v.isLt,Fin.ext_iff] using e

theorem selected (e : feasible x j a r v) (alone : ∀ i, feasible x j a r i → i = v) :
    takes x j a (some r) v = true := by
  apply takes_iff.mpr
  refine ⟨e,?_⟩
  intro i hi
  by_cases y : r.val ≤ (x i j).val
  · rw [alone i ⟨hi,y⟩]
    exact Nat.le_refl _
  · exact Nat.le_of_lt (higher (Nat.lt_of_lt_of_le (Nat.lt_of_not_le y) e.2))

theorem admitted (e : feasible x j a r v) : ∃ i, takes x j a (some r) i = true := by
  let l := ((List.finRange n).filter a).map (value x j)
  have q (i : Fin n) (u : a i = true) : value x j i ∈ l :=
    List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,u⟩,rfl⟩
  have ne : l ≠ [] := List.ne_nil_of_mem (q v e.1)
  obtain ⟨i,m,top⟩ := List.mem_map.mp (List.max_mem ne)
  have bound (z : Fin n) (h : a z = true) : value x j z ≤ value x j i := by
    rw [top]
    exact List.le_max_of_mem (q z h)
  apply Exists.intro i
  apply takes_iff.mpr
  refine ⟨⟨(List.mem_filter.mp m).2,?_⟩,bound⟩
  apply Nat.le_trans e.2
  exact Nat.le_of_not_lt (fun p => Nat.not_lt_of_le (bound v e.1) (higher p))

theorem staffing (e : d j = some r) : staffed x a d j = true ↔
    ∃ i, feasible x j (before x a d j) r i := by
  unfold staffed
  rw [e]
  simp only [Option.isNone_some,Bool.false_or,List.any_eq_true,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,(takes_iff.mp h).1⟩
  · rintro ⟨i,h⟩
    exact admitted h

theorem persists : before x a d k v = true ↔
    a v = true ∧ ∀ j < k, takes x j (before x a d j) (d j) v ≠ true := by
  induction k
  · simp [before]
  rename_i k ih
  rw [before,keep,Bool.and_eq_true,ih,Bool.not_eq_true',←Bool.not_eq_true]
  rw [and_assoc]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨p,q⟩ j h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|b
    · exact q
    · exact p j b
  · exact fun u => ⟨fun j h => u j (by omega),u k (by omega)⟩

end Pinwheel.Collective.Dispatch
