import Pinwheel.Collective.Cycle

/-! Count the successful tests separately from the time to the
next eligible test. Include one spare hit when observing through
the last raw tick. -/
namespace Pinwheel.Collective.Cycle

def hits (p q : Nat) : List Bool → Nat
  | [] => 0
  | x :: xs => (q == 0 && x).toNat + hits p (tick p q x) xs

variable {p q n : Nat}

theorem charge (r : q < p) (b : Bool) :
    (q == 0 && b).toNat*p + q ≤ 1 + tick p q b := by
  cases q <;> cases b <;> simp [tick]
  all_goals omega

theorem accounting (r : q < p) (xs : List Bool) :
    hits p q xs * p + q ≤ xs.length + act p xs q := by
  induction xs generalizing q
  · simp [hits]
  rename_i b xs ih
  rw [hits, Nat.add_mul, List.length_cons, cons]
  have a := charge r b
  have k := ih (q := tick p q b) (closed [b] r)
  omega

def Enough (p q fuel clocks : Nat) := p + clocks ≤ fuel*p + q

theorem spare {xs : List Bool} (r : q < p) (ok : Enough p q n xs.length) :
    hits p q xs < n := by
  have a := accounting r xs
  have h := closed xs r
  unfold Enough at ok
  apply Nat.lt_of_mul_lt_mul_right (a := p)
  omega

theorem Enough.step {k : Nat} (r : q < p) (ok : Enough p q n (k+1)) (b : Bool) :
    ∃ m, n = (q == 0 && b).toNat + m ∧ 0 < m ∧ Enough p (tick p q b) m k := by
  have atMost : (q == 0 && b).toNat < n := by
    simpa [hits] using spare (xs := [b]) r (by unfold Enough at *; simp; omega)
  let m := n - (q == 0 && b).toNat
  have eq : n = (q == 0 && b).toNat + m := by unfold m; omega
  refine ⟨m, eq, by omega, ?_⟩
  unfold Enough at ok ⊢
  rw [eq, Nat.add_mul] at ok
  have := charge r b
  omega

theorem ceiling (p q k : Nat) (pos : 0 < p) :
    Enough p q ((k+p-1)/p+1) k := by
  have h := Nat.mod_lt (k+p-1) pos
  have eq := Nat.div_add_mod (k+p-1) p
  unfold Enough
  rw [Nat.succ_mul, Nat.mul_comm _ p]
  omega

theorem hits_append (p q : Nat) (xs ys : List Bool) :
    hits p q (xs ++ ys) = hits p q xs + hits p (act p xs q) ys := by
  induction xs generalizing q
  · simp [hits]
  rename_i b xs ih
  simp [hits, cons, ih, Nat.add_assoc]

end Pinwheel.Collective.Cycle
