import Pinwheel.Collective.StandingsHorizon

/-! A supply of level x misses demand y by one unit at each cut y ≤ j < x. -/
namespace Pinwheel.Collective.Assignment

variable {xs ys us vs zs : List Nat} {x y a b d k n j m : Nat}

def Ordered (xs : List Nat) := xs.Pairwise (· ≤ ·)

def enough (j : Nat) (xs : List Nat) := xs.countP fun x => x ≤ j

def miss (x y j : Nat) := if y ≤ j ∧ j < x then 1 else 0

def gap (xs ys : List Nat) (j : Nat) :=
  (xs.zipWith (fun x y => miss x y j) ys).sum

def penalty (xs ys : List Nat) := (xs.zipWith (· - ·) ys).sum

def shared (xs ys : List Nat) := (xs.zipWith min ys).sum

def distance (xs ys : List Nat) := penalty xs ys + penalty ys xs

theorem countHead : enough j (x::xs) = enough j xs + if x ≤ j then 1 else 0 := by
  simp [enough,List.countP_cons]

theorem noMore (o : Ordered (x::xs)) (l : j < x) : enough j xs = 0 := by
  apply List.countP_eq_zero.mpr
  intro z p
  have u := (List.pairwise_cons.mp o).1 z p
  simp
  omega

theorem step : gap (x::xs) (y::ys) j = miss x y j + gap xs ys j := by
  simp [gap]

theorem lower (e : xs.length = ys.length) : enough j ys - enough j xs ≤ gap xs ys j := by
  induction xs generalizing ys
  · cases ys <;> simp [enough,gap] at e ⊢
  rename_i x xs ih
  cases ys
  · simp at e
  rename_i y ys
  have t := ih (ys:=ys) (by simpa using e)
  rw [step,countHead,countHead,miss]
  split <;> split <;> split <;> omega

theorem tight (p : Ordered xs) (q : Ordered ys) (e : xs.length = ys.length) :
    gap xs ys j = enough j ys - enough j xs := by
  induction xs generalizing ys
  · cases ys <;> simp [enough,gap] at e ⊢
  rename_i x xs ih
  cases ys
  · simp at e
  rename_i y ys
  rw [step,countHead,countHead,ih (ys:=ys) p.tail q.tail (by simpa using e),miss]
  have a := noMore (j:=j) p
  have b := noMore (j:=j) q
  split <;> split <;> split <;> omega

theorem common (e : xs.length = ys.length) : penalty xs ys + shared xs ys = xs.sum := by
  induction xs generalizing ys
  · simp [penalty,shared]
  rename_i x xs ih
  cases ys
  · simp at e
  rename_i y ys
  specialize ih (ys:=ys) (by simpa using e)
  simp only [penalty,shared,List.zipWith_cons_cons,List.sum_cons] at ih ⊢
  omega

theorem symmetric : shared xs ys = shared ys xs := by
  induction xs generalizing ys
  · simp [shared]
  rename_i x xs ih
  cases ys
  · simp [shared]
  rename_i y ys
  specialize ih (ys:=ys)
  simp only [shared,List.zipWith_cons_cons,List.sum_cons] at ih ⊢
  rw [Nat.min_comm,ih]

theorem identities (e : xs.length = ys.length) :
    penalty xs ys = xs.sum - shared xs ys ∧
    penalty ys xs = ys.sum - shared xs ys ∧
    distance xs ys = xs.sum + ys.sum - 2*shared xs ys := by
  have a := common e
  have b := common e.symm
  rw [symmetric (xs:=ys)] at b
  unfold distance
  omega

end Pinwheel.Collective.Assignment
