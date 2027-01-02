import Pinwheel.Collective.QuotaDifference

/-! Compare a column to one where the other party contributes a null row.
Their XOR masks the first difference by the original test on that row. -/
namespace Pinwheel.Collective.Quota

open Classical Conversation Crossing Formula

variable {X A : Type} {n m k r d : Nat} {q : Nat → Bool}
variable {f : Formula.Query A} {z : A} {fs : List (X → Bool)}

noncomputable def tally (v : Fin n → Prop) :=
  ((List.finRange n).map fun i => (decide (v i)).toNat).sum

noncomputable def ask (f : Formula.Query A) (n : Nat) (q : Nat → Bool) :
    Formula.Query (Fin n → A) :=
  fun x y => q (tally fun i => f (x i) (y i)) = true

def Null (f : Formula.Query A) (z : A) := ∀ x, ¬ f x z

def Columns (fs : List (X → Bool)) (f : Formula.Query A)
    (a : X → Fin n → A) (mask : X → Prop) (q : Nat → Bool) :=
  ∀ y : Fin n → A, In fs (fun x => mask x ∧ ask f n q (a x) y)

variable {a : X → Fin (n+1) → A} {mask : X → Prop}

theorem tally.succ (p : Fin (n+1) → Prop) :
    tally p = tally (fun i : Fin n => p i.succ) + (decide (p 0)).toNat := by
  simp [tally,List.finRange_succ,Nat.add_comm]
  rfl

theorem ask.succ (x : Fin (n+1) → A) (b : A) (y : Fin n → A) :
    ask f (n+1) q x (stitch (b,y)) ↔
      q (tally (fun i => f (x i.succ) (y i)) + (decide (f (x 0) b)).toNat) = true := by
  rw [ask,tally.succ]
  simp [stitch]
  rfl

theorem Columns.step (off : Null f z) (h : Columns fs f a mask q) (b : A) :
    Columns fs f (fun x i => a x i.succ) (fun x => mask x ∧ f (a x 0) b) (diff q) := by
  intro y
  apply In.col (Span.sum (h (stitch (z,y))) (h (stitch (b,y))))
  intro x
  unfold add
  simp only [ask.succ]
  rw [ask]
  by_cases m : mask x
  · by_cases p : f (a x 0) b <;> simp [p,m,off (a x 0),diff]
  simp [m]

theorem Columns.extract {a : X → Fin n → A} (off : Null f z) (h : Columns fs f a mask q)
    (odd : iter n q 0 = true) (y : Fin n → A) :
    In fs (fun x => mask x ∧ every f n (a x) y) := by
  induction n generalizing mask q
  · apply (h y).iff
    intro x
    simp [iter] at odd
    simp [ask,tally,odd,every]
  rename_i n ih
  have next := ih (h.step off (y 0)) odd (fun i => y i.succ)
  apply next.iff
  intro x
  simp [every,Fin.forall_fin_succ,and_assoc]

theorem extract {fs : List ((Fin n → A) → Bool)} (off : Null f z) (cols : ∀ y, In fs (fun x => ask f n q x y))
    (odd : iter n q 0 = true) :
    ∀ y, In fs (fun x => every f n x y) := by
  have h : Columns fs f id (fun _ => True) q := fun y => (cols y).iff (by simp)
  exact fun y => (h.extract off odd y).iff (by simp)

end Pinwheel.Collective.Quota
