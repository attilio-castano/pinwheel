import Pinwheel.Collective.HistogramLabels

/-! In each case one marginal shifts by a fixed stride along
the ambiguity. One residue computed locally gives all p labels. -/
namespace Pinwheel.Collective.Histogram

variable {u v w x y : Four} {g i j k n m : Int}
variable {p : Nat}

def marginal (v : Four) := v.h + v.a

def digit (n p : Int) (v : Four) := (marginal v / n) % p

def label (n : Int) (pos : 0 < p) (v : Four) : Fin p :=
  ⟨(digit n p v).toNat,by
    have := Int.emod_lt_of_pos (marginal v / n) (show 0 < (p : Int) by omega)
    unfold digit
    omega⟩

def Steps (x y : Four) (n m : Int) :=
  ∀ v, Kernel x y v → ∃ i, v.h+v.z = m*i ∧
    (marginal v = n*i ∨ marginal v = n*(-i)) ∧ (i = 0 → v = 0)

theorem labelMod (pos : 0 < p) (eq : label n pos u = label n pos v) :
    digit n p u = digit n p v := by
  have a := Int.emod_nonneg (marginal u/n) (show (p : Int) ≠ 0 by omega)
  have b := Int.emod_nonneg (marginal v/n) (show (p : Int) ≠ 0 by omega)
  have c := congrArg Fin.val eq
  dsimp [label,digit] at c ⊢
  omega

theorem stride (size : 0 < n) (pos : 0 < p)
    (eq : label n pos u = label n pos v) (dx : marginal (u-v) = n*i) :
    ∃ j : Int, i = p*j := by
  have same := labelMod pos eq
  change u.h-v.h+(u.a-v.a) = n*i at dx
  have e : marginal u = marginal v + n*i := by unfold marginal; omega
  have rel : marginal u / n = marginal v / n + i := by
    rw [e,Int.add_mul_ediv_left _ _ (by omega)]
  have a := Int.emod_add_mul_ediv (marginal u / n) p
  have b := Int.emod_add_mul_ediv (marginal v / n) p
  unfold digit at same
  refine ⟨(marginal u/n)/p - (marginal v/n)/p,?_⟩
  rw [Int.mul_sub]
  omega

theorem Steps.suffices (steps : Steps x y n m) (size : 0 < n) (pos : 0 < p)
    (lt : g < p*m) : Labelled x y g p := by
  refine ⟨label n pos,?_⟩
  intro u v hu hv a b eq
  have ker : Kernel x y (u-v) := by simp [Kernel,sub,diff,a,b,hu.1,hv.1]
  obtain ⟨i,amount,step,zero⟩ := steps _ ker
  have small := (extremes ker.1 (bounded hu hv)).2
  apply equal.mp
  apply zero
  rcases step with one|other
  · obtain ⟨j,rfl⟩ := stride size pos eq one
    have z := quiet small lt (k := j) (by rw [amount]; grind)
    rw [z,Int.mul_zero]
  obtain ⟨j,hj⟩ := stride size pos eq other
  have z := quiet small lt (k := -j) (by rw [amount]; grind)
  rw [show j = 0 by omega,Int.mul_zero] at hj
  omega

theorem Steps.square (size : 3 ≤ k) : Steps (fullX k) (fullY k) k (limit k) := by
  rintro v ⟨bal,l,r⟩
  dsimp [dot,fullX,fullY] at l r
  unfold total at bal
  refine ⟨v.z-v.h,?_,.inr ?_,?_⟩
  · unfold limit
    grind
  · unfold marginal
    grind
  intro eq
  have h : v.h = 0 := by grind
  simp [h,show k-1 ≠ 0 by omega,show k ≠ 0 by omega,Int.mul_eq_zero] at l r
  exact zero.mpr (by omega)

theorem Steps.window (n : Int) : Steps (chargeC n 1) (chargeE n 1) n (first n) := by
  rintro v ⟨bal,l,r⟩
  dsimp [dot,chargeC,chargeE] at l r
  unfold total at bal
  refine ⟨v.b-v.a,?_,.inl ?_,?_⟩
  · unfold first
    grind
  · unfold marginal
    grind
  intro eq
  apply zero.mpr
  grind

theorem labelledSquare (size : 3 ≤ k) (pos : 0 < p) :
    (∃ x y, Box k x ∧ Box k y ∧ Labelled x y g p) ↔ g < p*limit k := by
  constructor
  · rintro ⟨x,y,a,b,labelled⟩
    exact labelled.cap size a b
  intro lt
  exact ⟨_,_,(axes k size).1,(axes k size).2,(Steps.square size).suffices (by omega) pos lt⟩

theorem labelledWindow (size : 2 ≤ n) (pos : 0 < p) :
    Labelled (chargeC n 1) (chargeE n 1) g p ↔ g < p*first n := by
  exact ⟨fun ok => ok.window size,(Steps.window n).suffices (by omega) pos⟩

end Pinwheel.Collective.Histogram
