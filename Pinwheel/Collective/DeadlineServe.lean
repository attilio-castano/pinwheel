import Std

/-! Each job may consume one distinct option available by its deadline. Count dropped jobs. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}

/-- Jobs have deadlines A+1 through A+m. At most r may be dropped.
    Equal ready dates in different positions represent distinct resources. -/
inductive Serve : Nat → Nat → List Nat → Nat → Prop
  | done {A r : Nat} {gs : List Nat} : Serve A 0 gs r
  | drop {A m r : Nat} {gs : List Nat} : Serve (A+1) m gs r → Serve A (m+1) gs (r+1)
  | use {A m r : Nat} {gs us : List Nat} {g : Nat} : gs.Perm (g::us) → g ≤ A+1 →
      Serve (A+1) m us r → Serve A (m+1) gs r

def ready (d : Nat) (gs : List Nat) := gs.countP (fun g => decide (g ≤ d))

def Covers (A m : Nat) (gs : List Nat) (r : Nat) :=
  ∀ i, i ≤ m → i ≤ ready (A+i) gs + r

def Minimum (A m : Nat) (gs : List Nat) (r : Nat) :=
  Serve A m gs r ∧ ∀ x, Serve A m gs x → r ≤ x

theorem one (perm : gs.Perm (g::us)) (le : g ≤ d) : ready d gs = ready d us + 1 := by
  rw [ready,perm.countP_eq,List.countP_cons,if_pos (decide_eq_true le)]
  rfl

theorem Serve.necessary (ok : Serve A m gs r) : Covers A m gs r := by
  induction ok
  · intro i hi
    omega
  · rename_i a x b vs _ ih
    intro i hi
    cases i
    · omega
    rename_i i
    have p := ih i (by omega)
    rw [show a+1+i = a+(i+1) by omega] at p
    omega
  rename_i a x b vs ts y p before _ ih
  intro i hi
  cases i
  · omega
  rename_i i
  have enough := ih i (by omega)
  rw [one p (by omega),show a+(i+1) = a+1+i by omega]
  omega

theorem Covers.sufficient (enough : Covers A m gs r) : Serve A m gs r := by
  induction m generalizing A gs r
  · exact .done
  rename_i m ih
  cases r
  · have first := enough 1 (by omega)
    obtain ⟨g,mem,early⟩ := List.countP_pos_iff.mp (show 0 < ready (A+1) gs by omega)
    have le := of_decide_eq_true early
    have perm := List.perm_cons_erase mem
    refine .use perm le (ih ?_)
    intro i hi
    have atNext := enough (i+1) (by omega)
    rw [one perm (by omega),show A+(i+1) = A+1+i by omega] at atNext
    omega
  refine .drop (ih ?_)
  intro i hi
  have atNext := enough (i+1) (by omega)
  rw [show A+(i+1) = A+1+i by omega] at atNext
  omega

theorem feasible : Serve A m gs r ↔ Covers A m gs r := by
  exact ⟨Serve.necessary,Covers.sufficient⟩

def lack (A : Nat) (gs : List Nat) (i : Nat) := i - ready (A+i) gs

structure Last (f : Nat → Nat) (m i : Nat) : Prop where
  idx : i ≤ m
  peak : ∀ j, j ≤ m → f j ≤ f i
  last : ∀ j, j ≤ m → f i ≤ f j → j ≤ i

theorem findLast (f : Nat → Nat) (m : Nat) : ∃ i, Last f m i := by
  induction m
  · exact ⟨0,Nat.le_refl _,fun j hj => by simp [show j=0 by omega],fun j hj _ => hj⟩
  rename_i m ih
  obtain ⟨i,h⟩ := ih
  rcases Nat.lt_or_ge (f (m+1)) (f i) with small|big
  · refine ⟨i,Nat.le_succ_of_le h.idx,?_,?_⟩
    · intro j hj
      by_cases le : j ≤ m
      · exact h.peak _ le
      rw [show j=m+1 by omega]
      omega
    intro j hj cmp
    apply h.last j _ cmp
    by_cases le : j ≤ m
    · exact le
    rw [show j=m+1 by omega] at cmp
    omega
  refine ⟨m+1,Nat.le_refl _,?_,fun j hj _ => hj⟩
  intro j hj
  by_cases le : j ≤ m
  · exact Nat.le_trans (h.peak _ le) big
  simp [show j=m+1 by omega]

theorem Last.minimum (h : Last (lack A gs) m i) : Minimum A m gs (lack A gs i) := by
  constructor
  · apply Covers.sufficient
    intro j hj
    have := h.peak j hj
    unfold lack at *
    omega
  intro x serve
  have := serve.necessary i h.idx
  unfold lack
  omega

end Pinwheel.Collective.Deadline
