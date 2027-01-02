import Pinwheel.Collective.FlowQuietParity

/-! Read one unknown vacancy using only the final bit from each
trial. The adaptive part runs on the host between trials. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Prefix

inductive Tree where
  | say (j : Nat)
  | ask (k : Nat) (value : Bool) (yes no : Tree)
  deriving Repr

def Tree.run (bit : Nat → Bool) : Tree → Nat
  | .say j => j
  | .ask k value y n => if bit k = value then y.run bit else n.run bit

def Tree.cost : Tree → Nat
  | .say _ => 0
  | .ask _ _ y n => max y.cost n.cost + 1

def Tree.answers : Tree → List Nat
  | .say j => [j]
  | .ask _ _ y n => y.answers ++ n.answers

def signal (j k : Nat) := parity (min j k)

def bisect (start : Nat) : Nat → Tree
  | 0 => .say start
  | h+1 =>
    let middle := start + 2*2^h
    .ask (middle-1) (parity start) (bisect start h) (bisect middle h)

def recover (n : Nat) : Nat → Tree
  | 0 => .say 0
  | h+1 => .ask n false (bisect 0 h) (bisect 1 h)

variable {n h j a : Nat} (t : Tree)

theorem possible (bit : Nat → Bool) : t.run bit ∈ t.answers := by
  induction t
  · simp [Tree.run,Tree.answers]
  simp only [Tree.run,Tree.answers,List.mem_append]
  split <;> simp_all

theorem leaves : t.answers.length ≤ 2^t.cost := by
  induction t
  · simp [Tree.answers,Tree.cost]
  rename_i k value x y p q
  simp only [Tree.answers,Tree.cost,List.length_append,Nat.pow_succ]
  have z := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_left x.cost y.cost)
  have u := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_right x.cost y.cost)
  omega

theorem capacity (correct : ∀ j ≤ n, t.run (signal j) = j) :
    n+1 ≤ 2^t.cost := by
  apply Nat.le_trans _ (leaves t)
  rw [← List.length_range (n:=n+1)]
  apply List.nodup_range.length_le_of_subset
  intro j mem
  have h := List.mem_range.mp mem
  have m := possible t (signal j)
  rwa [correct j (by omega)] at m

theorem costBisect : (bisect a h).cost = h := by
  induction h generalizing a
  · rfl
  rename_i h ih
  simp only [bisect,Tree.cost,ih,Nat.max_self]

theorem cost : (recover n h).cost = h := by
  cases h <;> simp [recover,Tree.cost,costBisect]

theorem branch (same : j%2 = a%2) (d : Nat) (b : 0 < d) :
    signal j (a+2*d-1) = parity a ↔ j < a+2*d := by
  rw [Bool.eq_iff_iff]
  simp only [signal,parity,beq_iff_eq]
  omega

theorem locate (lo : a ≤ j) (hi : j < a + 2*2^h) (same : j%2 = a%2) :
    (bisect a h).run (signal j) = j := by
  induction h generalizing a
  · simp only [bisect,Tree.run]
    omega
  rename_i h ih
  rw [Nat.pow_succ] at hi
  simp only [bisect,Tree.run,branch same _ (Nat.two_pow_pos _)]
  split
  · exact ih lo (by assumption) same
  exact ih (by omega) (by omega) (by omega)

theorem correct (fits : n < 2^h) (bound : j ≤ n) :
    (recover n h).run (signal j) = j := by
  cases h
  · simp only [recover,Tree.run]
    omega
  rename_i h
  rw [Nat.pow_succ] at fits
  simp only [recover,Tree.run,signal,Nat.min_eq_left bound,parity,beq_eq_false_iff_ne]
  split <;> exact locate (by omega) (by omega) (by omega)

theorem optimal : (∃ q : Tree, q.cost ≤ h ∧ ∀ x ≤ n, q.run (signal x) = x) ↔ n < 2^h := by
  constructor
  · rintro ⟨q,d,exact0⟩
    exact Nat.le_trans (capacity q exact0) (Nat.pow_le_pow_right (by decide) d)
  intro fits
  exact ⟨recover n h,by simp [cost],fun _ => correct fits⟩

theorem fromTruncation {α : Type} {f : α → Nat} {trim : α → Nat → α}
    (p : Truncates n trim f) (fits : n < 2^h) (x : α) :
    (recover n h).run (fun k => parity (f (trim x k))) = f x := by
  have hit : (fun k => parity (f (trim x k))) = signal (f x) := by
    funext k
    rw [(p x).2]
    rfl
  rw [hit]
  exact correct fits (p x).1

end Prefix

end Pinwheel.Collective.Flow.Quiet
