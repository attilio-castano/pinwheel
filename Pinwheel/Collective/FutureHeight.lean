import Pinwheel.Collective.FutureEdge

/-! Count designated transitions on descending paths. Between counted
steps the state can move down by any amount. Thus the measured
quantity is the maximum for a chain, allowing arbitrary insertions. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}

def Peak (p : Nat → Prop) (k n : Nat) :=
  n ≤ k ∧ p n ∧ ∀ i, i ≤ k → p i → i ≤ n

theorem attain (p : Nat → Prop) (base : p 0) (k : Nat) : ∃ n, Peak p k n := by
  obtain ⟨d,⟨bound,yes⟩,best⟩ := leastOf (fun d => d ≤ k ∧ p (k-d))
    k ⟨Nat.le_refl _,by simpa⟩
  refine ⟨k-d,Nat.sub_le _ _,yes,?_⟩
  intro i le good
  have := best (k-i) ⟨Nat.sub_le _ _,by rwa [Nat.sub_sub_self le]⟩
  omega

def Walk (L : Order A) (R : A → A → Prop) : A → Nat → Prop
  | _, 0 => True
  | x, k+1 => ∃ j p, L.le j x ∧ L.le p j ∧ p ≠ j ∧ R j p ∧ Walk L R p k

variable {R S : A → A → Prop}

theorem Walk.up (w : Walk L R x n) (le : L.le x y) : Walk L R y n := by
  cases n
  · trivial
  obtain ⟨j,p,lo,h⟩ := w
  exact ⟨j,p,L.trans lo le,h⟩

theorem Walk.change (w : Walk L R x n) (use : ∀ j p, R j p → S j p) :
    Walk L S x n := by
  induction n generalizing x
  · trivial
  rename_i n ih
  obtain ⟨j,p,lo,lt,ne,hit,rest⟩ := w
  exact ⟨j,p,lo,lt,ne,use j p hit,ih rest⟩

theorem Walk.limit (w : Walk L R x n) (rank : A → Nat)
    (mono : ∀ {a b}, L.le a b → rank a ≤ rank b)
    (step : ∀ j p, L.le p j → p ≠ j → R j p → rank p < rank j) : n ≤ rank x := by
  induction n generalizing x
  · exact Nat.zero_le _
  rename_i n ih
  obtain ⟨j,p,lo,lt,ne,hit,rest⟩ := w
  exact Nat.le_trans (Nat.le_trans (Nat.succ_le_succ (ih rest)) (step j p lt ne hit)) (mono lo)

theorem Walk.bound (w : Walk L R x n) : n ≤ L.index x := by
  apply w.limit L.index _ fun _ _ h ne _ => L.index_lt h ne
  intro a b h
  by_cases eq : a = b
  · exact Nat.le_of_eq (congrArg _ eq)
  exact Nat.le_of_lt (L.index_lt h eq)

noncomputable def height (L : Order A) (R : A → A → Prop) (x : A) :=
  (attain (Walk L R x) trivial (L.index x)).choose

theorem height.attains (L : Order A) (R : A → A → Prop) (x : A) :
    Walk L R x (height L R x) := by
  exact (attain (Walk L R x) trivial (L.index x)).choose_spec.2.1

theorem Walk.high (w : Walk L R x n) : n ≤ height L R x := by
  exact (attain (Walk L R x) trivial (L.index x)).choose_spec.2.2 n w.bound w

theorem height.mono (h : L.le x y) : height L R x ≤ height L R y := by
  exact ((attains _ _ _).up h).high

end Pinwheel.Collective.Future
