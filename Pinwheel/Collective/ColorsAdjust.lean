import Pinwheel.Collective.ColorsRoute

/-! Equal totals leave complete freedom to redistribute matches
over starts independently on every row of a table. -/
namespace Pinwheel.Collective.Colors

open Retry

variable {k n : Nat} {c : Int} {p : SetOf n → Price k} {x : SetOf n}

def sameBill (p : SetOf n → Price k) (c : Int) := ∀ x, amount (p x) = c

def partialBill (p : SetOf n → Price k) (c : Int) (xs : List (SetOf n)) :=
  ∃ (w : Word n) (b : Int) (q : SetOf n → Price k), sameBill q c ∧
    (∀ y, Pays (read w y) b id (q y)) ∧ (∀ y ∈ xs, q y = p y)

theorem chargeStep (hk : 3 ≤ k) (ok : sameBill p c) {xs : List (SetOf n)}
    (less : ∀ y ∈ xs, More x y)
    (before : partialBill p c xs) : partialBill p c (x::xs) := by
  obtain ⟨w,b,q,s,all,old⟩ := before
  let delta : Price k := fun i => p x i - q x i
  have zero : amount delta = 0 := by rw [show amount delta = _ from amount_sub (p x) (q x),ok x,s x]; omega
  obtain ⟨u,v,a,le,lo,hi⟩ := prices_id (x := delta) (y := free) hk (by rw [zero,amount_free]; omega)
  let z := fun y i => q y i + (if outside x y then free else delta) i
  refine ⟨w ++ pick (gate x) u v,b+a,z,?_,?_,?_⟩
  · intro y
    dsimp only [z]
    rw [amount_add,s y]
    split <;> simp [zero,amount_free]
  · intro y
    rw [seq,selected le]
    cases h : outside x y
    · simpa [z,h,gate] using (all y).seq lo
    simpa [z,h,gate] using (all y).seq hi
  intro y m
  rcases List.mem_cons.mp m with rfl | laterRow
  · funext i
    simp [z,atRow,delta]
    omega
  simpa [z,catches.mpr (less y laterRow),free] using old y laterRow

theorem fill (hk : 3 ≤ k) (ok : sameBill p c) {xs : List (SetOf n)}
    (sort : xs.Pairwise More) : partialBill p c xs := by
  induction xs
  · let x : SetOf n := fun _ => false
    obtain ⟨u,_,b,_,lo,_⟩ := prices_id (x := p x) (y := p x) hk (Int.le_refl _)
    refine ⟨fixed _ u,b,fun _ => p x,fun _ => ok x,fun y => ?_,by simp⟩
    simpa using lo
  rename_i x xs ih
  obtain ⟨h,t⟩ := List.pairwise_cons.mp sort
  exact chargeStep hk ok h (ih t)

theorem assign (hk : 3 ≤ k) (ok : sameBill p c) :
    ∃ w : Word n, ∃ b, ∀ y, Pays (read w y) b id (p y) := by
  obtain ⟨w,b,q,_,all,done⟩ := fill hk ok (order n)
  exact ⟨w,b,fun y => done y (enumerate y) ▸ all y⟩

end Pinwheel.Collective.Colors
