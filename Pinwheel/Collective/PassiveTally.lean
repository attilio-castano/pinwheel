import Pinwheel.Collective.PassiveRoles

/-! Group the tests by plan, then add counts. Any change of output
alphabet can be done at the leaves, including parity. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {P : Trial p q → Prop} {r : Tree p q A} {z : Panel p q}
variable {m n' : Nat} {B : Type}
open Options (hits)
open Pooling (bit)
variable {xs ys : List (Fin q)} {d : Fin q} {i' : Fin p}
variable {u' v' : Panel p q → Nat}
variable {out : Nat → A}

noncomputable def value (i : Fin p) (z : Panel p q) := bit (plans z i.val)
noncomputable def total (n : Nat) (z : Panel p q) := hits (plans z) n

theorem Solves.plus (left : Solves P u' t k) (right : Solves P v' n m) :
    Solves P (fun z => u' z + v' z) (t+n) (k+m) := by
  exact left.bind (g := fun a z => a + v' z) fun a => right.map (fun b => a + b)

theorem value.roles (i : Fin p) : value (q := q) i = fun z => bit (group i (List.finRange q) z) := by
  funext z
  simp [value,plans.iff,group,available]

theorem value.high (i : Fin p) (q : Nat) : Solves High (value (q := q) i) q 1 := by
  rw [value.roles]
  simpa using (group.scan i (List.finRange q)).map bit

theorem value.mixed (i : Fin p) (pos : 0 < k) (fit : 2*k ≤ q) :
    Solves Allowed (value (q := q) i) (q-k) k := by
  rw [value.roles,show q-k = (q-2*k)+k by omega]
  exact (group.combine i (xs := List.finRange q) (n := q-2*k) (by simp; omega) pos).map bit

theorem total.start (P : Trial p q → Prop) : Solves P (total 0) 0 0 := by
  exact Solves.fixed P 0 0 0

theorem total.next (lt : n < p) {m' : Nat} (left : Solves P (total n) t k)
    (right : Solves P (value ⟨n,lt⟩) m m') :
    Solves P (total (n+1)) (t+m) (k+m') := by
  exact left.plus right

theorem total.high (fit : n ≤ p) (q : Nat) :
    Solves (p := p) (q := q) High (total n) (n*q) n := by
  induction n
  · rw [Nat.zero_mul]; exact total.start _
  rename_i n ih
  rw [Nat.succ_mul]
  exact total.next fit (ih (by omega)) (value.high _ _)

theorem total.mixed (fit : n ≤ p) (lo : n ≤ k) (hi : k ≤ n*(q/2)) :
    Solves (p := p) (q := q) Allowed (total n) (n*q-k) k := by
  induction n generalizing k
  · rw [Nat.zero_mul] at hi ⊢
    rw [show k = 0 by omega]
    exact total.start _
  rename_i n ih
  rw [Nat.succ_mul] at hi ⊢
  let last := min (q/2) (k-n)
  have room : 2 ≤ q := by
    by_cases h : q/2 = 0
    · rw [h,Nat.mul_zero] at hi; omega
    omega
  have valid : 0 < last ∧ 2*last ≤ q := by unfold last; omega
  have large : n ≤ n*(q/2) := Nat.le_mul_of_pos_right n (by omega)
  have rest : n ≤ k-last ∧ k-last ≤ n*(q/2) := by unfold last; omega
  have l := ih (k := k-last) (by omega) rest.1 rest.2
  have h := total.next fit l (value.mixed _ valid.1 valid.2)
  have : k-last ≤ n*q := Nat.le_trans rest.2 (Nat.mul_le_mul_left _ (by omega))
  exact h.more (by omega) (by omega)

theorem borderHigh :
    Solves (p := p) (q := q) High count (p*q) p ∧
    Solves (p := p) (q := q) High parity (p*q) p := by
  have ok := total.high (Nat.le_refl p) q
  exact ⟨ok,ok.map (fun x => x%2)⟩

theorem borderMixed (lo : p ≤ k) (hi : k ≤ p*(q/2)) :
    Solves (p := p) (q := q) Allowed count (p*q-k) k ∧
    Solves (p := p) (q := q) Allowed parity (p*q-k) k := by
  have ok := total.mixed (Nat.le_refl p) lo hi
  exact ⟨ok,ok.map (fun x => x%2)⟩

end Pinwheel.Collective.Passive
