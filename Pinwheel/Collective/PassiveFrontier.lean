import Pinwheel.Collective.PassiveOdd

/-! The elementary tests attain the joint time and positive-hit
lower bound for even widths and for odd widths at least five,
once at least one hit per plan is allowed. -/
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

theorem total.cross (fit : n+2 ≤ p) (odd : q = 2*m+1) (room : 2 ≤ m)
    (left : Solves (p := p) (q := q) Allowed (total n) t k) :
    Solves (p := p) (q := q) Allowed (total (n+2)) (t+q) (k+q) := by
  let i : Fin p := ⟨n,by omega⟩
  let j : Fin p := ⟨n+1,fit⟩
  have eq : total (p := p) (q := q) (n+2) = fun z => total n z + (value i z + value j z) := by
    funext z
    simp [total,hits,value,i,j,Nat.add_assoc]
  rw [eq]
  exact left.plus (partner i j odd room)

theorem total.extra (fit : n ≤ p) (odd : q = 2*m+1) (room : 2 ≤ m)
    (free : 2*k ≤ n) :
    Solves (p := p) (q := q) Allowed (total n) (n*q-(n*m+k)) (n*m+k) := by
  induction k generalizing n
  · apply total.mixed fit
    · exact Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.mul_le_mul_left _ (by omega)
  rename_i k ih
  obtain ⟨j,eq⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  subst n
  have prior := ih (n := j) (by omega) (by omega)
  have pair := total.cross fit odd room prior
  have enough : j*m+k ≤ j*q := by
    have more := Nat.mul_le_mul_left j (show m+1 ≤ q by omega)
    rw [Nat.mul_succ] at more
    omega
  rw [Nat.add_mul,Nat.add_mul]
  exact pair.more (by omega) (by omega)

theorem reach (width : 2 ≤ q) (ne : q ≠ 3) (budget : p ≤ k) (notFull : 2*k ≤ p*q) :
    Solves (p := p) (q := q) Allowed count (p*q-k) k := by
  by_cases fit : k ≤ p*(q/2)
  · exact (borderMixed budget fit).1
  have odd : q = 2*(q/2)+1 := by
    by_cases even : q = 2*(q/2)
    · rw [even,Nat.mul_left_comm] at notFull; omega
    omega
  have eq : p*q = 2*(p*(q/2))+p := by
    exact (congrArg (p*·) odd).trans (by rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_one])
  have pair := total.extra (k := k-p*(q/2)) (Nat.le_refl p) odd (by omega) (by omega)
  rw [show p*(q/2)+(k-p*(q/2)) = k by omega] at pair
  exact pair

theorem frontier (width : 2 ≤ q) (ne : q ≠ 3) (budget : p ≤ k)
    (out : Nat → A) (sensitive : Changes (p := p) (q := q) (out ∘ count)) :
    Solves (p := p) (q := q) Allowed (out ∘ count) t k ↔ p*q ≤ t+k ∧ p*q ≤ 2*t := by
  constructor
  · rintro ⟨tree,legal,go⟩
    exact settleBoth sensitive legal go
  rintro ⟨time,cap⟩
  have lo : 2*p ≤ p*q := Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.mul_le_mul_left _ width)
  let used := min k (p*q/2)
  have best := reach (p := p) (k := used) width ne (by omega) (by omega)
  exact (best.map out).more (by omega) (by omega)

theorem positive (budget : p ≤ k)
    (out : Nat → A) (sensitive : Changes (p := p) (q := q) (out ∘ count)) :
    Solves (p := p) (q := q) High (out ∘ count) t k ↔ p*q ≤ t := by
  constructor
  · rintro ⟨tree,legal,go⟩
    exact settleHigh sensitive legal go
  intro room
  exact ((borderHigh (p := p) (q := q)).1.map out).more room budget

theorem scaleTime (budget : 10 ≤ k) :
    (Solves (p := 10) (q := 24) Allowed count t k ↔ 240 ≤ t+k ∧ 120 ≤ t) ∧
    (Solves (p := 10) (q := 24) Allowed parity t k ↔ 240 ≤ t+k ∧ 120 ≤ t) := by
  have eq : 10*24 ≤ 2*t ↔ 120 ≤ t := by omega
  have first := frontier (p := 10) (q := 24) (t := t) (by decide) (by decide)
    budget id count.changes
  have second := frontier (p := 10) (q := 24) (t := t) (by decide) (by decide)
    budget (fun x => x%2) parity.changes
  rw [eq] at first second
  exact ⟨first,second⟩

end Pinwheel.Collective.Passive
