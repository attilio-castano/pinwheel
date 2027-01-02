import Pinwheel.Collective.Retry

/-! Three choices have the same length and exactly the same cost.
One spare physical phase suffices. The last tick in each frame
is R (miss) for false or P (pass) for true. -/
namespace Pinwheel.Collective.Retry

open Cycle (off)

inductive Mode where
  | keep | merge | swap
  deriving DecidableEq, Repr

def cell : Mode → List Bool
  | .keep => [false,false,false]
  | .merge => [false,true,false]
  | .swap => [true,true,false]

def effect (mode : Mode) (i q : Nat) :=
  match mode with
  | .keep => q
  | .merge => if q = i then i+1 else q
  | .swap => if q = i then i+1 else if q = i+1 then i else q

def block (k i : Nat) (m : Mode) :=
  off (k-2-i) ++ cell m ++ off (k-1+i)

variable {q n k i : Nat} (hk : 3 ≤ k) (inRange : q < k)

include hk in
theorem scroll (inRange : q < k) (bound : q+n < 3*k) :
    run k q (off n) < k ∧
    ((q+n < k ∧ run k q (off n) = q+n ∧ cost k q (off n) = n) ∨
     (k ≤ q+n ∧ q+n < 2*k ∧ run k q (off n)+k = q+n ∧ cost k q (off n)+1 = n) ∨
     (2*k ≤ q+n ∧ run k q (off n)+2*k = q+n ∧ cost k q (off n)+2 = n)) := by
  induction n generalizing q
  · exact ⟨inRange,Or.inl ⟨inRange,rfl,rfl⟩⟩
  rename_i n ih
  have more : move k q false < k := by
    simp [move]
    grind
  specialize ih more (by simp [move]; grind)
  have step : run k q (off (n+1)) = run k (move k q false) (off n) := by
    rw [off,List.replicate_succ]
    rfl
  rw [step,show off (n+1) = false :: off n by simp [off,List.replicate_succ],cost]
  simp only [fee,Bool.false_eq_true,and_false,or_false]
  by_cases lt : q < k-1
  · rw [if_pos lt]
    have eq : move k q false = q+1 := by simp [move,lt]
    rw [eq] at ih ⊢
    omega
  rw [if_neg lt]
  have eq : move k q false = 0 := by simp [move,show q = k-1 by omega]
  rw [eq] at ih ⊢
  omega

include hk in
theorem short (le : q < k) (m : Mode) :
    run k q (cell m) = effect m 1 (run k q (off 3)) ∧
    cost k q (cell m) = cost k q (off 3) := by
  have three : off 3 = [false,false,false] := rfl
  rw [three]
  cases m
  · exact ⟨rfl,rfl⟩
  all_goals by_cases lt : q < k-2
  all_goals simp only [cell,run,List.foldl_cons,List.foldl_nil,cost,move,fee,effect,
    Bool.false_eq_true, and_false,or_false,if_false,if_true,and_true]
  all_goals grind

include hk in
theorem placed (le : q < k) (site : i+1 < k) (m : Mode) :
    run k q (block k i m) = effect m i q ∧ cost k q (block k i m) = 2*k-2 := by
  have cut := scroll hk le (n := k-2-i) (by omega)
  have body := short hk cut.1 m
  rw [block,sum,sum,join,join,body.1,body.2]
  have triple : off (k-2-i) ++ off 3 = off (k+1-i) := by
    rw [off,off,List.replicate_append_replicate,show k-2-i+3 = k+1-i by omega]
    rfl
  rw [← join,← sum,triple]
  have start := scroll hk le (n := k+1-i) (by omega)
  have inside : effect m 1 (run k q (off (k+1-i))) < k := by
    cases m <;> simp only [effect] <;> grind
  have rest := scroll hk inside (n := k-1+i) (by omega)
  clear cut body triple inside
  cases m <;> simp only [effect] at rest ⊢
  all_goals repeat' split at rest
  all_goals repeat' split
  all_goals omega

end Pinwheel.Collective.Retry
